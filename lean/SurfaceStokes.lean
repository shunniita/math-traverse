module

public import VectorCalculus
public import SpatialGeometry

@[expose] public section
namespace MathTraverse.SurfaceStokes

open MeasureTheory Set
open scoped Interval Matrix

abbrev Plane := ℝ × ℝ
abbrev Space := Fin 3 → ℝ

def coordinateVector (i : Fin 3) : Space := Pi.single i 1

noncomputable def curlAt (D : Space →L[ℝ] Space) : Space :=
  ![D (coordinateVector 1) 2 - D (coordinateVector 2) 1,
    D (coordinateVector 2) 0 - D (coordinateVector 0) 2,
    D (coordinateVector 0) 1 - D (coordinateVector 1) 0]

private theorem linearMap_apply_by_components (D : Space →L[ℝ] Space) (v : Space) (j : Fin 3) :
    D v j = ∑ i, v i * D (coordinateVector i) j := by
  have decomposition : (∑ i, v i • coordinateVector i) = v := by
    funext k
    simp [coordinateVector, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite]
  conv_lhs => rw [← decomposition]
  simp [map_sum, Finset.sum_apply, Pi.smul_apply]

theorem curl_flux_identity (D : Space →L[ℝ] Space) (u v : Space) :
    curlAt D ⬝ᵥ (u ⨯₃ v) = (D u ⬝ᵥ v) - (D v ⬝ᵥ u) := by
  simp only [curlAt, cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val,
    linearMap_apply_by_components D u, linearMap_apply_by_components D v]
  ring

private noncomputable def dotDifferential (u v : Space) (du dv : Plane →L[ℝ] Space) : Plane →L[ℝ] ℝ :=
  ∑ i, (u i • (ContinuousLinearMap.proj i).comp dv + v i • (ContinuousLinearMap.proj i).comp du)

private theorem dotDifferential_apply (u v : Space) (du dv : Plane →L[ℝ] Space) (w : Plane) :
    dotDifferential u v du dv w = u ⬝ᵥ dv w + du w ⬝ᵥ v := by
  simp only [dotDifferential, sum_apply, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, dotProduct, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem hasFDerivAt_dot {u v : Plane → Space} {du dv : Plane →L[ℝ] Space} {p : Plane}
    (left : HasFDerivAt u du p) (right : HasFDerivAt v dv p) :
    HasFDerivAt (fun x => u x ⬝ᵥ v x) (dotDifferential (u p) (v p) du dv) p := by
  unfold dotDifferential dotProduct
  apply HasFDerivAt.fun_sum
  intro i _
  have leftComponent := (ContinuousLinearMap.proj i).hasFDerivAt.comp p left
  have rightComponent := (ContinuousLinearMap.proj i).hasFDerivAt.comp p right
  exact leftComponent.mul rightComponent

theorem stokes_rectangular_surface_patch {a b : Plane} (ordered : a ≤ b)
    (surface : Plane → Space) (dSurface : Plane → Plane →L[ℝ] Space)
    (ddSurface : Plane → Plane →L[ℝ] (Plane →L[ℝ] Space))
    (field : Space → Space) (dField : Space → Space →L[ℝ] Space)
    (surfaceDerivative : ∀ p, HasFDerivAt surface (dSurface p) p)
    (surfaceSecondDerivative : ∀ p, HasFDerivAt dSurface (ddSurface p) p)
    (fieldDerivative : ∀ x, HasFDerivAt field (dField x) x)
    (integrable : IntegrableOn (fun p => curlAt (dField (surface p)) ⬝ᵥ
      (dSurface p (1, 0) ⨯₃ dSurface p (0, 1))) (Icc a b)) :
    (∫ p in Icc a b, curlAt (dField (surface p)) ⬝ᵥ (dSurface p (1, 0) ⨯₃ dSurface p (0, 1))) =
      (∫ u in a.1..b.1, field (surface (u, a.2)) ⬝ᵥ dSurface (u, a.2) (1, 0)) +
      (∫ v in a.2..b.2, field (surface (b.1, v)) ⬝ᵥ dSurface (b.1, v) (0, 1)) -
      (∫ u in a.1..b.1, field (surface (u, b.2)) ⬝ᵥ dSurface (u, b.2) (1, 0)) -
      (∫ v in a.2..b.2, field (surface (a.1, v)) ⬝ᵥ dSurface (a.1, v) (0, 1)) := by
  let U (p : Plane) : Space := field (surface p)
  let DU (p : Plane) := (dField (surface p)).comp (dSurface p)
  let P (p : Plane) := U p ⬝ᵥ dSurface p (1, 0)
  let Q (p : Plane) := U p ⬝ᵥ dSurface p (0, 1)
  let DP (p : Plane) := dotDifferential (U p) (dSurface p (1, 0)) (DU p) ((ddSurface p).flip (1, 0))
  let DQ (p : Plane) := dotDifferential (U p) (dSurface p (0, 1)) (DU p) ((ddSurface p).flip (0, 1))
  have pullbackDerivative (p : Plane) : HasFDerivAt U (DU p) p :=
    (fieldDerivative (surface p)).comp p (surfaceDerivative p)
  have tangentDerivative (p e : Plane) : HasFDerivAt (fun x => dSurface x e) ((ddSurface p).flip e) p := by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      (surfaceSecondDerivative p).clm_apply (hasFDerivAt_const e p)
  have pDerivative (p : Plane) : HasFDerivAt P (DP p) p :=
    hasFDerivAt_dot (pullbackDerivative p) (tangentDerivative p (1, 0))
  have qDerivative (p : Plane) : HasFDerivAt Q (DQ p) p :=
    hasFDerivAt_dot (pullbackDerivative p) (tangentDerivative p (0, 1))
  have flux (p : Plane) : DQ p (1, 0) - DP p (0, 1) =
      curlAt (dField (surface p)) ⬝ᵥ (dSurface p (1, 0) ⨯₃ dSurface p (0, 1)) := by
    dsimp only [DP, DQ]
    rw [dotDifferential_apply, dotDifferential_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.flip_apply, second_derivative_symmetric surfaceDerivative (surfaceSecondDerivative p) (1, 0) (0, 1),
      curl_flux_identity]
    dsimp only [DU, ContinuousLinearMap.comp_apply]
    ring
  have pContinuous : ContinuousOn P (Icc a b) := fun p _ => (pDerivative p).continuousAt.continuousWithinAt
  have qContinuous : ContinuousOn Q (Icc a b) := fun p _ => (qDerivative p).continuousAt.continuousWithinAt
  have green := VectorCalculus.green_theorem_rectangle P Q DP DQ ordered pContinuous qContinuous
    (fun p _ => pDerivative p) (fun p _ => qDerivative p) (by simpa only [flux] using integrable)
  simpa only [flux, P, Q, U] using green

end MathTraverse.SurfaceStokes
