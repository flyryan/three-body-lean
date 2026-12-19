module

public import Four.Directions

/-! Rank-two affine shapes and Newton's equations over a time field.
The entries m are the gravitational parameters G mᵢ. -/
@[expose] public section
noncomputable section
namespace Four
open Tilt
open scoped Matrix

abbrev Row (ι F : Type) := ι → V F

variable {F ι : Type} [Field F]

def Apart (q : Row ι F) := ∀ i j, i ≠ j → q i ≠ q j

/-- Coordinates, with arbitrary common translation. -/
structure Chart (D : Derivation ℤ F F) (q : Row ι F) (x y : V F) (a b : ι → F) : Prop where
  free : x ⨯₃ y ≠ 0
  da : ∀ i, a i ∈ still D
  db : ∀ i, b i ∈ still D
  repr : ∀ i j, q i - q j = (a i - a j) • x + (b i - b j) • y

def Leaves (D : Derivation ℤ F F) (q : Row ι F) :=
  ∃ i j k l, ((q j-q i) ⨯₃ (q k-q i)) ⬝ᵥ (diffV D (q l) - diffV D (q i)) ≠ 0

theorem independent {x y : V F} (h : x ⨯₃ y ≠ 0) {a b : F} (e : a • x + b • y = 0) :
    a = 0 ∧ b = 0 := by
  have g := congrArg (fun z => x ⨯₃ z) e
  simp only [map_add,map_smul,cross_self,smul_zero,zero_add,map_zero] at g
  have h' : b = 0 := (smul_eq_zero.mp g).resolve_right h
  rw [h',zero_smul,add_zero] at e
  exact ⟨(smul_eq_zero.mp e).resolve_right (fun hx => h (by rw [hx,map_zero,LinearMap.zero_apply])),h'⟩

theorem chart_cross (x y : V F) (a b c d : F) :
    (a • x+b • y) ⨯₃ (c • x+d • y) = (a*d-b*c) • (x ⨯₃ y) := by
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,cross_self,smul_zero,
    add_zero,zero_add,smul_smul,sub_smul]
  rw [←cross_anticomm x y,smul_neg]
  module

theorem free_left {x y : V F} (h : x ⨯₃ y ≠ 0) : x ≠ 0 := by
  intro e
  exact h (by rw [e,map_zero,LinearMap.zero_apply])

variable [Fintype ι] [LinearOrder F] [Roots F]

def force (m : ι → F) (q : Row ι F) (i : ι) : V F :=
  ∑ j, (m j * (len (q j-q i))⁻¹ ^ 3) • (q j - q i)

structure Flow (D : Derivation ℤ F F) (q : Row ι F) (m : ι → F) : Prop where
  pos : ∀ i, 0 < m i
  fixed : ∀ i, m i ∈ still D
  apart : Apart q
  newton : ∀ i, diffV D (diffV D (q i)) = force m q i

end Four
