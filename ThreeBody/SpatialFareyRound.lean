module

public import ThreeBody.SpatialFareyMove

/-! # Each unfinished round at least doubles the first denominator -/
@[expose] public section
open Set
namespace ThreeBody.Space
namespace Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
variable {D n m k l : ℕ} {q p : ℚ} {G ε y d a b c : ℝ} {M : Masses}


namespace Box
variable {B : Box}

def round (B : Box) (D : ℕ) : Box × List ℕ :=
  let r := B.shrinkU D
  let l := r.1.shrinkL D
  (l.1,r.2++l.2)

def Ahead (D : ℕ) (d : ℝ) (B : Box) :=
  B.u+B.v≤D → d<(B.center:ℝ)

lemma round_count (B : Box) (D : ℕ) : (B.round D).2.length=2*width D := by
  simp only [round,shrinkU,shrinkL,List.length_append,probes,two_mul]

lemma round_ok (z : Bracket D d B) (h : Diagram d a b c) (g : Ahead D d B) :
    let C := (B.round D).1
    Bracket D d C ∧ Ahead D d C ∧ (C.u+C.v≤D → 2*B.u ≤ C.u) := by
  let k := (seek (B.testU D) (width D) 0).1
  let A := B.upper k
  have ha : Bracket D d A := z.upper_valid h k (z.seekU h).1
  have h₁ : A.u+A.v≤D → (A.center:ℝ)<d := upper_stops h k (z.seekU h).2
  let j := (seek (A.testL D) (width D) 0).1
  let C := A.lower j
  have hc : Bracket D d C := ha.lower_valid h j (ha.seekL h).1
  have h₂ : Ahead D d C := lower_stops h j (ha.seekL h).2
  refine ⟨hc,h₂,?_⟩
  change C.u+C.v≤D → 2*B.u≤C.u
  intro hC
  have hA : A.u+A.v≤D := by
    simp only [C,lower] at hC
    omega
  have hB : B.u+B.v≤D := by
    simp only [A,upper] at hA
    omega
  have hk : 0<k := Nat.pos_of_ne_zero fun e => by
    have : (B.center:ℝ)<d := by simpa only [A,e,upper_zero] using h₁ hA
    exact this.not_ge (g hB).le
  have hj : 0<j := Nat.pos_of_ne_zero fun e => by
    have : d<(A.center:ℝ) := by simpa only [C,e,lower_zero] using h₂ hC
    exact this.not_ge (h₁ hA).le
  have hl := Nat.le_mul_of_pos_left A.v hj
  have hr := Nat.le_mul_of_pos_left B.u hk
  change 2*B.u≤B.u+j*A.v
  change B.u≤k*B.u at hr
  have hx : B.u≤A.v := hr.trans (Nat.le_add_left _ _)
  omega

end Box

end Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
end ThreeBody.Space
