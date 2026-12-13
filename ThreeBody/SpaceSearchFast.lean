module

public import ThreeBody.SpaceSearchStage

/-! # Termination and certified rational output of the dyadic search -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Search

variable {v : ℝ → Sphere} {a : ℕ → Sphere} {T : ℝ}
  {o : Oracle} {b : Box} {ε : ℚ}
variable {u : ℝ} {l r : ℚ}

variable {M : Masses} {m : Weights}

def Hit (o : Oracle) (ε : ℚ) : Prop := ∃ j, check o ε (stage o ε j) = true

theorem hit_iff (H : Accurate o a T) (D : DiskData v a) (hε : 0 < ε) :
    Hit o ε ↔ ∃ u, |u| < 1 ∧ stamp (v u) = T := by
  constructor
  · rintro ⟨j,h⟩
    exact attains h (H.onBox _) D
  rintro ⟨x,hx,h⟩
  exact (H.stage_eventually D hx h hε).exists

def firstStage (o : Oracle) (ε : ℚ) (h : Hit o ε) : ℕ := Nat.find h

theorem first_ok (h : Hit o ε) :
    check o ε (stage o ε (firstStage o ε h)) = true := Nat.find_spec h

theorem first_le (h : Hit o ε) {j : ℕ} (ok : check o ε (stage o ε j) = true) :
    firstStage o ε h ≤ j := Nat.find_min' h ok

/-- This routine uses no enumeration of bracket candidates. The range proof
is erased when compiled. Data consist only of the two sources of rational
approximations and the rational tolerance. -/
def fast (o : Oracle) (m : Weights) (ε : ℚ) (h : Hit o ε) : Packet :=
  issue o m (stage o ε (firstStage o ε h))

theorem fast_spec (hm : Reliable m M) (H : Accurate o a T) (D : DiskData v a)
    (h : Hit o ε) :
    let p := fast o m ε h
    p.AccurateFor M a T ∧ p.verify ε = some p.output ∧
    (∃! u, |u| < 1 ∧ stamp (v u) = T) ∧
    ∀ u, |u| < 1 → stamp (v u) = T → ‖projected M (v u) - realize p.output‖ < (ε:ℝ) := by
  have h₁ := issue_accurate H hm (stage o ε (firstStage o ε h))
  have h₂ := issue_passes (first_ok h) m
  obtain ⟨hu,hp⟩ := Packet.verified h₂ h₁ D
  exact ⟨h₁,h₂,hu,fun u h₃ h₄ => (hp u h₃ h₄).2.2⟩

def forecast (o : Oracle) (m : Weights) (ε : ℚ) (H : Accurate o a T)
    (D : DiskData v a) (hε : 0 < ε) (hr : ∃ u, |u| < 1 ∧ stamp (v u) = T) : Packet :=
  fast o m ε ((hit_iff H D hε).mpr hr)

theorem forecast_spec (hm : Reliable m M) (H : Accurate o a T) (D : DiskData v a)
    (hε : 0 < ε) (hr : ∃ u, |u| < 1 ∧ stamp (v u) = T) :
    let p := forecast o m ε H D hε hr
    p.AccurateFor M a T ∧ p.verify ε = some p.output ∧
    ∀ u, |u| < 1 → stamp (v u) = T → ‖projected M (v u) - realize p.output‖ < (ε:ℝ) := by
  obtain ⟨h₁,h₂,_,h₃⟩ := fast_spec hm H D ((hit_iff H D hε).mpr hr)
  exact ⟨h₁,h₂,h₃⟩

end Search

end ThreeBody.Space
