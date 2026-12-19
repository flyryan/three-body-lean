module

public import Ridge.Offset

@[expose] public section
noncomputable section
namespace Ridge
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle interaction
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c d : ℝ} {k : ℝ}

open Sail

namespace Oriented
variable (p : Oriented m u b x y z k)
include p

lemma separation (h : Apart u) (i j : ι) :
    ((tag m u i j).2-(tag m u i j).1^2)*(len (u j-u i)^2)^2 =
      ((tall m u y j-tall m u y i)*(offset m u x k j-offset m u x k i))^2 := by
  obtain ⟨l,a,b⟩ := p.coordinate h i j
  dsimp only [spine,width] at l a b
  linear_combination len (u j-u i)^2 * b -
    congrArg (fun t : ℝ=> t^2) a + (offset m u x k j-offset m u x k i)^2*l

lemma split (h : Apart u) (i j : ι) :
    mixed (tag m u i j) ↔ tall m u y i≠tall m u y j ∧ offset m u x k i≠offset m u x k j := by
  by_cases v : i=j
  · subst j
    simp [mixed,tag,profile]
  have a := p.separation h i j
  have w := pow_pos (pow_pos (len_pos (sub_ne_zero.mpr (h j i (Ne.symm v)))) 2) 2
  rw [mixed,←sub_pos,←mul_pos_iff_of_pos_right w,a,sq_pos_iff,mul_ne_zero_iff,
    sub_ne_zero,sub_ne_zero]
  exact and_congr ne_comm ne_comm

lemma mark (h : Apart u) (e : mixed (tag m u i j)) :
    angle u x j-angle u x i=spine k (tag m u i j)/width k (tag m u i j)*
      (offset m u x k j-offset m u x k i) := by
  have a : 0<width k (tag m u i j) := by
    unfold width; unfold mixed at e
    nlinarith [sq_nonneg (k+(tag m u i j).1)]
  obtain ⟨_,l,r⟩ := p.coordinate h i j
  apply mul_right_cancel₀ (sub_ne_zero.mpr ((p.split h i j).mp e).2.symm)
  rw [←l,mul_assoc _ (offset m u x k j-offset m u x k i),←sq,←r,
    ←mul_assoc,div_mul_cancel₀ _ a.ne']
end Oriented

end Ridge
