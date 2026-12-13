module

public import ThreeBody.SpaceAnalyticCoord

/-! # Scalar arithmetic needed by the entire normalized vector field -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

/-- A backend may use rounded enclosures. No algebraic law for their
implementation, not even associativity of addition, is required. -/
structure Ops (α : Type) where
  literal : ℚ → α
  add : α → α → α
  sub : α → α → α
  mul : α → α → α

structure Models {α : Type} (A : Ops α) (Rel : α → ℝ → Prop) : Prop where
  literal : ∀ q : ℚ, Rel (A.literal q) (q:ℝ)
  add : ∀ {x y a b}, Rel x a → Rel y b → Rel (A.add x y) (a+b)
  sub : ∀ {x y a b}, Rel x a → Rel y b → Rel (A.sub x y) (a-b)
  mul : ∀ {x y a b}, Rel x a → Rel y b → Rel (A.mul x y) (a*b)

structure Params (α : Type) where
  inv₁ : α
  inv₂ : α
  inv₃ : α
  c₁ : α
  c₂ : α
  c₃ : α
  energy : α
  delta : α

structure Represents {α : Type} (Rel : α → ℝ → Prop) (P : Params α)
    (M : Masses) (e δ : ℝ) : Prop where
  inv₁ : Rel P.inv₁ M.m₁⁻¹
  inv₂ : Rel P.inv₂ M.m₂⁻¹
  inv₃ : Rel P.inv₃ M.m₃⁻¹
  c₁ : Rel P.c₁ (Space.c₁ M)
  c₂ : Rel P.c₂ (Space.c₂ M)
  c₃ : Rel P.c₃ (Space.c₃ M)
  energy : Rel P.energy e
  delta : Rel P.delta δ

def Tracks {α : Type} (Rel : α → ℝ → Prop) (v : Coord → α) (x : Sphere) : Prop :=
  ∀ i, Rel (v i) (sample x i)

variable {α : Type} {A : Ops α} {Rel : α → ℝ → Prop}
  {P : Params α} {M : Masses} {e δ : ℝ} {x : Sphere} {v : Coord → α}

def Ops.neg (A : Ops α) (x : α) := A.sub (A.literal 0) x

lemma Models.neg (H : Models A Rel) {x : α} {a : ℝ} (h : Rel x a) :
    Rel (A.neg x) (-a) := by
  simpa [Ops.neg] using H.sub (H.literal 0) h

lemma Models.zero (H : Models A Rel) : Rel (A.literal 0) 0 := by
  simpa using H.literal 0

lemma Models.two (H : Models A Rel) : Rel (A.literal 2) 2 := by
  simpa using H.literal 2

lemma Models.neg_two (H : Models A Rel) : Rel (A.literal (-2)) (-2) := by
  simpa using H.literal (-2)

lemma Models.half (H : Models A Rel) : Rel (A.literal (1/2)) (1/2) := by
  simpa using H.literal (1/2)

lemma Models.quarter (H : Models A Rel) {x : α} {a : ℝ} (h : Rel x a) :
    Rel (A.mul x (A.literal (1/4))) (a/4) := by
  have he : ((1/4:ℚ):ℝ) = 1/4 := by norm_num
  simpa only [he,mul_one_div] using H.mul h (H.literal (1/4))

lemma Models.eighth (H : Models A Rel) {x : α} {a : ℝ} (h : Rel x a) :
    Rel (A.mul x (A.literal (1/8))) (a/8) := by
  have he : ((1/8:ℚ):ℝ) = 1/8 := by norm_num
  simpa only [he,mul_one_div] using H.mul h (H.literal (1/8))

lemma Models.square (H : Models A Rel) {x : α} {a : ℝ} (h : Rel x a) :
    Rel (A.mul x x) (a^2) := by
  rw [pow_two]
  exact H.mul h h

end Arithmetic

end ThreeBody.Space
