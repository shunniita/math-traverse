module

public import NaturalNumbers
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.LinearAlgebra.Dual.Defs

@[expose] public section
namespace MathTraverse.CategoricalStructures

open CategoryTheory CategoryTheory.Limits

universe u

theorem mono_iff_injective {X Y : Type u} (f : X → Y) :
    Mono (TypeCat.ofHom f) ↔ Function.Injective f :=
  ofHom_mono_iff_injective f

theorem epi_iff_surjective {X Y : Type u} (f : X → Y) :
    Epi (TypeCat.ofHom f) ↔ Function.Surjective f :=
  ofHom_epi_iff_surjective f

theorem product_universal_property {X A B : Type*} (f : X → A) (g : X → B) :
    ∃! h : X → A × B, Prod.fst ∘ h = f ∧ Prod.snd ∘ h = g := by
  refine ⟨fun x => (f x, g x), ⟨rfl, rfl⟩, ?_⟩
  rintro h ⟨fst, snd⟩
  funext x
  exact Prod.ext (congrFun fst x) (congrFun snd x)

theorem quotient_universal_property {X Y : Type*} (s : Setoid X) (f : X → Y)
    (respects : ∀ x y, s.r x y → f x = f y) :
    ∃! g : Quotient s → Y, g ∘ Quotient.mk s = f := by
  refine ⟨Quotient.lift f respects, rfl, ?_⟩
  intro g agrees
  funext q
  induction q using Quotient.inductionOn with
  | _ x => exact congrFun agrees x

structure PointedEndomorphism where
  Carrier : Type
  point : Carrier
  step : Carrier → Carrier

@[ext]
structure PointedEndomorphism.Hom (A B : PointedEndomorphism) where
  toFun : A.Carrier → B.Carrier
  map_point : toFun A.point = B.point
  map_step : ∀ x, toFun (A.step x) = B.step (toFun x)

instance : Category PointedEndomorphism where
  Hom := PointedEndomorphism.Hom
  id _ := ⟨id, rfl, fun _ => rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun, (congrArg g.toFun f.map_point).trans g.map_point,
    fun x => (congrArg g.toFun (f.map_step x)).trans (g.map_step (f.toFun x))⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def naturalPointedEndomorphism : PointedEndomorphism := ⟨Natural, .zero, .succ⟩

def natural_is_initial : IsInitial naturalPointedEndomorphism := by
  refine IsInitial.ofUniqueHom (fun X => ⟨iterate X.point X.step, rfl, fun _ => rfl⟩) ?_
  intro X f
  apply PointedEndomorphism.Hom.ext
  funext n
  change f.toFun n = iterate X.point X.step n
  induction n with
  | zero => exact f.map_point
  | succ n ih => exact (f.map_step n).trans (congrArg X.step ih)

theorem double_dual_naturality {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) :
    f.dualMap.dualMap.comp (Module.Dual.eval K V) = (Module.Dual.eval K W).comp f :=
  Module.Dual.eval_naturality f

end MathTraverse.CategoricalStructures
