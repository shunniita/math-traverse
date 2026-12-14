module

public import Logic

@[expose] public section

namespace MathTraverse.SetsAndMaps

def union {A : Type u} (X Y : A → Prop) : A → Prop := fun a => X a ∨ Y a
def intersection {A : Type u} (X Y : A → Prop) : A → Prop := fun a => X a ∧ Y a
def complement {A : Type u} (X : A → Prop) : A → Prop := fun a => ¬ X a

theorem complement_union {A : Type u} (X Y : A → Prop) :
    complement (union X Y) = intersection (complement X) (complement Y) := by
  funext a
  exact propext Logic.not_or_iff

theorem complement_intersection {A : Type u} (X Y : A → Prop) :
    complement (intersection X Y) = union (complement X) (complement Y) := by
  funext a
  exact propext Logic.not_and_iff

def equivalenceClass {A : Type u} (S : Setoid A) (a : A) : A → Prop := S.r a

theorem classes_equal_of_related {A : Type u} {S : Setoid A} {a b : A} (h : S.r a b) :
    equivalenceClass S a = equivalenceClass S b := by
  funext x
  change S.r a x = S.r b x
  exact propext ⟨S.trans (S.symm h), S.trans h⟩

theorem classes_equal_of_overlap {A : Type u} {S : Setoid A} {a b x : A}
    (ha : equivalenceClass S a x) (hb : equivalenceClass S b x) :
    equivalenceClass S a = equivalenceClass S b :=
  classes_equal_of_related (S.trans ha (S.symm hb))

theorem member_of_own_class {A : Type u} (S : Setoid A) (a : A) :
    equivalenceClass S a a :=
  S.refl a

def image {A : Type u} {B : Type v} (f : A → B) (X : A → Prop) : B → Prop :=
  fun b => ∃ a, X a ∧ f a = b

def preimage {A : Type u} {B : Type v} (f : A → B) (Y : B → Prop) : A → Prop :=
  fun a => Y (f a)

theorem image_preimage_of_surjective {A : Type u} {B : Type v}
    (f : A → B) (onto : ∀ b, ∃ a, f a = b) (Y : B → Prop) :
    image f (preimage f Y) = Y := by
  funext b
  apply propext
  constructor
  · intro ⟨a, ha, he⟩
    exact he ▸ ha
  · intro hb
    obtain ⟨a, ha⟩ := onto b
    refine ⟨a, ?_, ha⟩
    change Y (f a)
    rwa [ha]

theorem preimage_union {A : Type u} {B : Type v} (f : A → B) (Y Z : B → Prop) :
    preimage f (union Y Z) = union (preimage f Y) (preimage f Z) := rfl

theorem preimage_intersection {A : Type u} {B : Type v} (f : A → B) (Y Z : B → Prop) :
    preimage f (intersection Y Z) = intersection (preimage f Y) (preimage f Z) := rfl

theorem compose_assoc {A : Type u} {B : Type v} {C : Type w} {D : Type z}
    (f : A → B) (g : B → C) (h : C → D) : (h ∘ g) ∘ f = h ∘ (g ∘ f) := rfl

theorem inverse_exists_of_bijective {A : Type u} {B : Type v} (f : A → B)
    (injective : ∀ ⦃a b⦄, f a = f b → a = b) (surjective : ∀ b, ∃ a, f a = b) :
    ∃ g : B → A, (∀ a, g (f a) = a) ∧ (∀ b, f (g b) = b) := by
  let g (b : B) := Classical.choose (surjective b)
  have right (b : B) : f (g b) = b := Classical.choose_spec (surjective b)
  exact ⟨g, fun a => injective (right (f a)), right⟩

theorem inverse_unique {A : Type u} {B : Type v} {f : A → B} {g h : B → A}
    (left : ∀ a, g (f a) = a) (right : ∀ b, f (h b) = b) : g = h := by
  funext b
  exact (congrArg g (right b).symm).trans (left (h b))

end MathTraverse.SetsAndMaps
