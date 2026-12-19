module

public import Beam.Pluck

@[expose] public section
noncomputable section
namespace Beam
open Set Filter Topology Polynomial

open Four Tilt Horizon
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}

variable {X Y Z : ι → ℝ} {a c o i : ι}

def area (o a c : ι) (Y Z : ι → ℝ) :=
  (Y a-Y o)*(Z c-Z o) - (Y c-Y o)*(Z a-Z o)

def pick (o a c i : ι) : Label → ι := ![o,a,c,i]

lemma determinant (X Y Z : ι → ℝ) (o a c i : ι) :
    tri (cut (pick o a c i) X) (cut (pick o a c i) Y) (cut (pick o a c i) Z) =
      (X i-X o)*area o a c Y Z - (X a-X o)*area o i c Y Z -
        (X c-X o)*area o a i Y Z := by
  have w (f : ι → ℝ) : cut (pick o a c i) f=![f a-f o,f c-f o,f i-f o] := by
    funext j;fin_cases j <;> rfl
  simp only [w,tri,Matrix.vec3_dotProduct,cross_apply,Matrix.cons_val,area]
  ring

structure Grid (ι : Type) where
  o : ι
  a : ι
  c : ι
  p : ι → ℝ
  r : ι → ℝ
  a₁ : p a=1
  a₂ : r a=0
  c₁ : p c=0
  c₂ : r c=1
  o₁ : p o=0
  o₂ : r o=0

def frame (w : area o a c Y Z≠0) : Grid ι where
  o := o
  a := a
  c := c
  p i := area o i c Y Z/area o a c Y Z
  r i := area o a i Y Z/area o a c Y Z
  a₁ := div_self w
  a₂ := by simp [area]
  c₁ := by simp [area]
  c₂ := div_self w
  o₁ := by simp [area]
  o₂ := by simp [area]

def Grid.err (L : Grid ι) (X : ι → ℝ) (i : ι) :=
  (X i-X L.o) - (X L.a-X L.o)*L.p i - (X L.c-X L.o)*L.r i

def Grid.Holds (L : Grid ι) (X : ι → ℝ) := ∀ i,L.err X i=0

lemma fit (w : area o a c Y Z≠0) (X : ι → ℝ) :
    (frame w).Holds X ↔ ∀ i,tri (cut (pick o a c i) X)
      (cut (pick o a c i) Y) (cut (pick o a c i) Z)=0 := by
  apply forall_congr'
  intro i
  rw [determinant]
  simp only [Grid.err,frame]
  field_simp
  rw [mul_zero]

lemma own (w : area o a c Y Z≠0) : (frame w).Holds Y ∧ (frame w).Holds Z :=
  ⟨(fit w _).mpr (fun _ => diag1 _ _),(fit w _).mpr (fun _ => diag2 _ _)⟩

lemma find_pivot (o : ι) {Y Z : ι → ℝ}
    (h : ∀ r s : ℝ, (∀ i,r*(Y i-Y o)+s*(Z i-Z o)=0) → r=0 ∧ s=0) :
    ∃ a c,area o a c Y Z≠0 := by
  by_contra! bad
  have k (i : ι) := (h (Z i-Z o) (-(Y i-Y o)) (fun j => by
    rw [neg_mul,←sub_eq_add_neg,mul_comm (Z i-Z o)]
    exact bad j i)).2
  have hY (i : ι) := neg_eq_zero.mp (k i)
  exact one_ne_zero (h 1 0 (fun i => by rw [hY i,mul_zero,zero_mul,add_zero])).1

end Beam
