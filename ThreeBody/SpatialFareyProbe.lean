module

public import ThreeBody.SpatialFareyLarge

/-! # Searching a whole run of neighboring fractions at once -/
@[expose] public section
open Set
namespace ThreeBody.Space
namespace Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
variable {D n m k l : ℕ} {q p : ℚ} {G ε y d a b c : ℝ} {M : Masses}


def width (D : ℕ) := D.log2 + 1

namespace Box
variable {B : Box}

def testU (B : Box) (D j : ℕ) : Bool :=
  decide ((B.upper j).v≤D ∧ quick (B.upper j).right=18)

def testL (B : Box) (D j : ℕ) : Bool :=
  decide ((B.lower j).u≤D ∧ quick (B.lower j).left≠18)

def shrinkU (B : Box) (D : ℕ) : Box × List ℕ :=
  let z := seek (B.testU D) (width D) 0
  (B.upper z.1,z.2)

def shrinkL (B : Box) (D : ℕ) : Box × List ℕ :=
  let z := seek (B.testL D) (width D) 0
  (B.lower z.1,z.2)

lemma testU_iff (B : Box) (D j : ℕ) (h : Diagram d a b c) :
    B.testU D j=true ↔ (B.upper j).v≤D ∧ d<((B.upper j).right:ℝ) := by
  rw [testU,decide_eq_true_eq,test h]

lemma testL_iff (B : Box) (D j : ℕ) (h : Diagram d a b c) :
    B.testL D j=true ↔ (B.lower j).u≤D ∧ ((B.lower j).left:ℝ)<d := by
  rw [testL,decide_eq_true_eq,Ne,test h,not_lt,
    le_iff_lt_or_eq (a:=((B.lower j).left:ℝ)),or_iff_left (h.irrational _).1.symm]

lemma Bracket.seekU (z : Bracket D d B) (h : Diagram d a b c) :
    let j := (seek (B.testU D) (width D) 0).1
    B.testU D j=true ∧ B.testU D (j+1)=false := by
  apply found
  · rw [testU_iff _ _ _ h,upper_zero]
    exact ⟨z.v_bound,z.hi⟩
  have hx : D<2^width D := Nat.lt_log2_self
  have he := Nat.le_mul_of_pos_right (2^width D) z.u
  apply Bool.eq_false_iff.mpr
  rw [Ne,testU_iff _ _ _ h,zero_add]
  intro hh
  have := hh.1
  simp only [upper] at this
  omega

lemma Bracket.seekL (z : Bracket D d B) (h : Diagram d a b c) :
    let j := (seek (B.testL D) (width D) 0).1
    B.testL D j=true ∧ B.testL D (j+1)=false := by
  apply found
  · rw [testL_iff _ _ _ h,lower_zero]
    exact ⟨z.u_bound,z.lo⟩
  have hx : D<2^width D := Nat.lt_log2_self
  have he := Nat.le_mul_of_pos_right (2^width D) z.v
  apply Bool.eq_false_iff.mpr
  rw [Ne,testL_iff _ _ _ h,zero_add]
  intro hh
  have := hh.1
  simp only [lower] at this
  omega

end Box

end Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
end ThreeBody.Space
