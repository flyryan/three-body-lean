module

public import Beam.Motion
public import Outbound.Separate

@[expose] public section
noncomputable section
namespace Beam
open Set Filter Topology Polynomial

open Four Tilt Horizon
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Chords Finset
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}

def drive (m X : ι → ℝ) (i : ι) := ∑ j,m j*kick (X j-X i)
def Pulls (m X : ι → ℝ) (r : ℝ) : Prop :=
  ∀ i j,drive m X i-drive m X j=r*(X i-X j)

def Ordered (X Y : ι → ℝ) : Prop :=
  ∀ i j,i≠j → (0<X i-X j ∧ 0<Y i-Y j) ∨ (X i-X j<0 ∧ Y i-Y j<0)

lemma positive {x : ℝ} (h : 0<x) : 0<kick x := by
  rw [kick,abs_of_pos h]
  positivity

lemma negative {x : ℝ} (h : x<0) : kick x<0 := by
  have w := positive (neg_pos.mpr h)
  rwa [kick_neg,neg_pos] at w

lemma inward (p : ∀ i,0<m i) (a : Pulls m X r) (e : X i<X j) : r<0 := by
  have ne : (Finset.univ : Finset ι).Nonempty := ⟨i,mem_univ _⟩
  obtain ⟨c,_,d⟩ := exists_max_image univ X ne
  obtain ⟨b,_,g⟩ := exists_min_image univ X ne
  have u := (g i (mem_univ _)).trans_lt (e.trans_le (d j (mem_univ _)))
  have f : 0<drive m X b := by
    refine Finset.sum_pos' (fun t _ => mul_nonneg (p t).le ?_)
      ⟨c,mem_univ _,mul_pos (p _) (positive (sub_pos.mpr u))⟩
    exact mul_nonneg (sub_nonneg.mpr (g t (mem_univ t))) (by positivity)
  have h : drive m X c≤0 := by
    refine Finset.sum_nonpos fun t _ => mul_nonpos_of_nonneg_of_nonpos (p t).le ?_
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (d t (mem_univ t))) (by positivity)
  exact neg_of_mul_neg_left ((a c b).symm.trans_lt (sub_neg.mpr (h.trans_lt f))) (sub_nonneg.mpr u.le)

lemma inv_sq {x y : ℝ} (a : 0<x) (h : x≤y) : kick y≤kick x := by
  have b := a.trans_le h
  have f {z : ℝ} (u : 0<z) : kick z=(z^2)⁻¹ := by
    rw [kick,abs_of_pos u]
    field_simp
  rw [f a,f b]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by gcongr)

lemma descend {x y : ℝ} (a : (0<x ∧ 0<y) ∨ (x<0 ∧ y<0)) (w : x≤y) :
    kick y≤kick x := by
  rcases a with a|a
  · exact inv_sq a.1 w
  have g := inv_sq (neg_pos.mpr a.2) (neg_le_neg w)
  rwa [kick_neg,kick_neg,neg_le_neg_iff] at g

end Beam
