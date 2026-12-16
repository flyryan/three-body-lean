module

public import ThreeBody.SpatialTransferLattice

/-! # Moving one unit across a change of order -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Transfer
open Rarity.Arc
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}

lemma part_mono (n : ℕ) : Monotone (part n) := fun _ _ h =>
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg n)

lemma steps : part n (j+1)=part n j+1/(n:ℝ) := by
  simp [part,add_div]

lemma adjacent (h : Best k) (hq : onset k<q) :
    ∀ᶠ n in atTop, 0<n ∧ ∃ j, 0<j ∧ 2*(j+1)<n ∧
      Room (part n j) ∧ Room (part n (j+1)) ∧ edge (part n j)≤q ∧ q<edge (part n (j+1)) := by
  filter_upwards [grid h hq] with n hn
  obtain ⟨hp,i,l,hi,hs,ht,hu,hv⟩ := hn
  obtain ⟨j,hij,hjl,h₁,h₂⟩ := chain (fun m => edge (part n m)) hi.le hu.le hv
  have a := hs.1.trans_le (part_mono n hij)
  have b := (part_mono n hjl).trans_lt ht.2
  have hj := part_mono n (Nat.le_succ j)
  refine ⟨hp,j,?_,?_,⟨a,hj.trans_lt b⟩,⟨a.trans_le hj,b⟩,h₁,h₂⟩
  · by_contra! he
    simp [show j=0 by omega,part] at a
    norm_num at a
  · have hx : (0:ℝ)<n := by exact_mod_cast hp
    rw [part,div_lt_iff₀ hx] at b
    exact_mod_cast (show (2:ℝ)*↑(j+1)<↑n by linarith only [b])

end Transfer
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
