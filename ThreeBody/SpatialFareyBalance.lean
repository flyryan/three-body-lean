module

public import ThreeBody.SpatialFareyMass

/-! # Comparable denominators occur at arbitrarily large caps -/
@[expose] public section
noncomputable section
open Set
namespace ThreeBody.Space
namespace Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
variable {D n m k l : ℕ} {q p : ℚ} {G ε y d a b c : ℝ} {M : Masses}


namespace Box
variable {B : Box}


def Costly (D : ℕ) (d : ℝ) : Prop :=
  ∃ B : Box, Ready D d B ∧ D^2 ≤ 2*B.u*B.v

lemma Bracket.up (z : Bracket D d B) (hs : B.u≤B.v) (hl : (B.center:ℝ)<d) :
    Costly (B.u+B.v) d := by
  have he : (B.lower 1).left=B.center := by
    simpa only [lower_zero] using B.lower_center 0
  have hv := z.v
  have hu := z.u
  refine ⟨B.lower 1,⟨⟨z.toUnit.lower 1,?_,?_,z.floor.trans (z.toUnit.grows _),?_,z.hi⟩,?_⟩,?_⟩
  · simp [lower]
  · simp [lower]
  · rwa [he]
  · simp only [lower,one_mul];omega
  simp only [lower,one_mul]
  nlinarith only [Nat.mul_le_mul_left (B.u+B.v) hs]

lemma Bracket.down (z : Bracket D d B) (hs : B.v≤B.u) (hr : d<(B.center:ℝ)) :
    Costly (B.u+B.v) d := by
  have he : (B.upper 1).right=B.center := by
    simpa only [upper_zero] using B.upper_center 0
  have hv := z.v
  have hu := z.u
  refine ⟨B.upper 1,⟨⟨z.toUnit.upper 1,?_,?_,z.floor,z.lo,?_⟩,?_⟩,?_⟩
  · simp [upper]
  · simp [upper,add_comm]
  · rwa [he]
  · simp only [upper,one_mul];omega
  simp only [upper,one_mul]
  nlinarith only [Nat.mul_le_mul_left (B.u+B.v) hs]

theorem Ready.larger_cap (z : Ready D d B) (h : Diagram d a b c) :
    ∃ E>D, Costly E d := by
  have hd := z.done
  rcases le_total B.u B.v with hu|hv
  · obtain ⟨k,m,ha,hc⟩ := z.toBracket.hold_left h
    refine ⟨_,?_,ha.up ?_ hc⟩ <;> simp only [Box.upper] <;> omega
  obtain ⟨k,m,ha,hc⟩ := z.toBracket.hold_right h
  refine ⟨_,?_,ha.down ?_ hc⟩ <;> simp only [lower] <;> omega

end Box

end Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
end ThreeBody.Space
