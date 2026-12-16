module

public import ThreeBody.SpatialFareyProbe

/-! # Alternating strict comparisons across a rational mediant -/
@[expose] public section
open Set
namespace ThreeBody.Space
namespace Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
variable {D n m k l : ℕ} {q p : ℚ} {G ε y d a b c : ℝ} {M : Masses}


namespace Box
variable {B : Box}


lemma Bracket.upper_valid (z : Bracket D d B) (h : Diagram d a b c) (k : ℕ)
    (hk : B.testU D k=true) : Bracket D d (B.upper k) := by
  obtain ⟨hu,hv⟩ := (testU_iff _ _ _ h).mp hk
  exact ⟨z.toUnit.upper k,z.u_bound,hu,z.floor,z.lo,hv⟩

lemma Bracket.lower_valid (z : Bracket D d B) (h : Diagram d a b c) (k : ℕ)
    (hk : B.testL D k=true) : Bracket D d (B.lower k) := by
  obtain ⟨hu,hv⟩ := (testL_iff _ _ _ h).mp hk
  exact ⟨z.toUnit.lower k,hu,z.v_bound,z.floor.trans (z.toUnit.grows _),hv,z.hi⟩

lemma upper_stops (h : Diagram d a b c) (m : ℕ) (no : B.testU D (m+1)=false)
    (can : (B.upper m).u+(B.upper m).v≤D) :
    ((B.upper m).center:ℝ)<d := by
  have hl : (B.upper (m+1)).v≤D := by
    simp only [upper,Nat.succ_mul] at can ⊢
    omega
  apply lt_of_le_of_ne _ (h.irrational _).1.symm
  apply le_of_not_gt
  intro ht
  rw [←upper_center] at ht
  have := (testU_iff _ _ _ h).mpr ⟨hl,ht⟩
  simp [no] at this

lemma lower_stops (h : Diagram d a b c) (m : ℕ) (no : B.testL D (m+1)=false)
    (can : (B.lower m).u+(B.lower m).v≤D) :
    d<((B.lower m).center:ℝ) := by
  have hl : (B.lower (m+1)).u≤D := by
    simp only [lower,Nat.succ_mul] at can ⊢
    omega
  apply lt_of_le_of_ne _ (h.irrational _).1
  apply le_of_not_gt
  intro ht
  rw [←lower_center] at ht
  have := (testL_iff _ _ _ h).mpr ⟨hl,ht⟩
  simp [no] at this

end Box

end Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
end ThreeBody.Space
