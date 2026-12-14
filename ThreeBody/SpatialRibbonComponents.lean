module

public import ThreeBody.SpatialRibbonFamily
public import ThreeBody.SpaceNewtonRibbonCuts

/-! # Separating all seven connected episodes on every admissible path -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Newton.Ribbon.SevenRun
open ThreeBody.Release

variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {x l t y : ℝ} {r : ℚ} {m n : ℕ} {ws : List Piece}

/-- Require separators between the visits, in addition to accounting
for all the local minima of the three distances. -/
def divided (m : ℕ) (r : ℚ) (ws : List Piece) :=
  divides (units m) (seed m r).clock (targets m) 12
    (ws.map (band (units m))) sevenCuts

def verify (m : ℕ) (r : ℚ) (ws : List Piece) :=
  check m r ws && divided m r ws

def Components (F : ℝ → Triple3) :=
  Set.ncard ((connectedComponentIn (CloseTimes F 0 12)) '' CloseTimes F 0 12) = 7

theorem components (hm : 0 < m) (hr : r ≤ 1/65536) (ok : verify m r ws = true)
    (hx : |x| ≤ 1) (h : Inputs (r:ℝ) (2*x) M Q V)
    (H : MaximalFlight M Q V D F) : Components F := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
  refine seven_components (b₁ := seed m r) (C := settings m r) Family.reference
    (h.constants.near hr) H hx ?_ ?_ ha (count m) hb
  · rw [show (settings m r).size = units m from rfl,initial hm]
    simpa only [seed,Rat.cast_mul,Rat.cast_ofNat] using h.position.norm
  · rw [speed]
    simpa only [seed,Rat.cast_mul,Rat.cast_ofNat] using h.velocity.norm

/-- The complete certificate for any admissible real input. -/
theorem answer (hm : 0 < m) (hr : r ≤ 1/65536) (ok : verify m r ws = true)
    (hl : |l| ≤ 2) (h : Inputs (r:ℝ) l M Q V) :
    ∃ D F, MaximalFlight M Q V D F ∧ Result D F (l/2) ∧ Components F := by
  obtain ⟨D,F,H,ha⟩ := full hm hr (Bool.and_eq_true_iff.mp ok).1 hl h
  have hx : |l/2| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  exact ⟨D,F,H,ha,components hm hr ok hx (by rwa [show 2*(l/2) = l by ring]) H⟩

end ThreeBody.Space.Newton.Ribbon.SevenRun
