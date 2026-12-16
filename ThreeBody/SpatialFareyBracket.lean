module

public import ThreeBody.SpatialFareyGap

/-! # A certificate for the two closest admissible ratios of different orders -/
@[expose] public section
open Set
namespace ThreeBody.Space
namespace Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
variable {D n m k l : ℕ} {q p : ℚ} {G ε y d a b c : ℝ} {M : Masses}


namespace Box
variable {B : Box}

/-- The threshold need only be in the open interval. -/
structure Bracket (D : ℕ) (d : ℝ) (B : Box) : Prop extends Unit B where
  u_bound : B.u≤D
  v_bound : B.v≤D
  floor : 59/100≤B.left
  lo : (B.left:ℝ)<d
  hi : d<(B.right:ℝ)

structure Ready (D : ℕ) (d : ℝ) (B : Box) : Prop extends Bracket D d B where
  done : D<B.u+B.v

def check (B : Box) (D : ℕ) : Bool :=
  decide (0<B.u ∧ 0<B.v ∧ B.u*B.r=B.l*B.v+1 ∧ B.u≤D ∧ B.v≤D ∧
    59/100≤B.left ∧ quick B.left=16 ∧ quick B.right=18 ∧ D<B.u+B.v)

lemma checked (h : Diagram d a b c) (hc : B.check D=true) : Ready D d B := by
  rw [check,decide_eq_true_eq] at hc
  obtain ⟨hu,hv,he,hi,hj,hl,h₁,h₂,hk⟩ := hc
  have hlo := (le_of_not_gt (mt (test h B.left).mpr
    (show quick B.left≠18 by omega))).lt_of_ne (h.irrational B.left).1.symm
  exact ⟨⟨⟨hu,hv,he⟩,hi,hj,hl,hlo,(test h _).mp h₂⟩,hk⟩

lemma Ready.around (h : Ready D d B) (hq : q.den≤D) : q≤B.left ∨ B.right≤q := by
  by_contra! he
  exact h.done.not_ge ((h.toUnit.gap he.1 he.2).trans hq)

lemma Ready.smaller (h : Ready D d B) (hq : q.den≤D) :
    (q:ℝ)<d ↔ q≤B.left := by
  constructor
  · intro hh
    exact (h.around hq).resolve_right (fun hm =>
      hh.not_ge (h.hi.le.trans (Rat.cast_le.mpr hm)))
  exact fun ha => (Rat.cast_le.mpr ha).trans_lt h.lo

lemma Ready.larger (h : Ready D d B) (hq : q.den≤D) :
    d<(q:ℝ) ↔ B.right≤q := by
  constructor
  · intro hh
    exact (h.around hq).resolve_left (fun hm =>
      hh.not_ge ((Rat.cast_le.mpr hm).trans h.lo.le))
  exact fun ha => h.hi.trans_le (Rat.cast_le.mpr ha)

lemma Bracket.inputs (h : Bracket D d B) (hg : 0<G) :
    (∃ M, Input G B.left M ∧ B.left.den≤D) ∧
    (∃ N, Input G B.right N ∧ B.right.den≤D) := by
  obtain ⟨M,hM⟩ := input_exists (q:=B.left) hg (by simpa using (Rat.cast_le (K:=ℝ)).mpr h.floor)
  obtain ⟨N,hN⟩ := input_exists (q:=B.right) hg
    (by simpa using (Rat.cast_le (K:=ℝ)).mpr (h.floor.trans h.toUnit.ordered.le))
  exact ⟨⟨M,hM,(denominator B.l h.u).trans h.u_bound⟩,
    ⟨N,hN,(denominator B.r h.v).trans h.v_bound⟩⟩

end Box

end Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
end ThreeBody.Space
