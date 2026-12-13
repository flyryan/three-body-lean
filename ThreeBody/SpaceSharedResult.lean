module

public import ThreeBody.SpaceSharedPage

/-! # A robust physical bracket using two reads from a single stored page -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Horizon
namespace Shared
open Steps
variable {M : Masses} {z : ℝ → Phase} {e s u h t b d T L ε : ℝ} {A B I : Sphere}
  {m j k N : ℕ} {l r : ℚ} {back : Bool} {P : Plan} {x y : E} {X V : Triple3}
  {i : Choices} {D : Set ℝ} {f : ℝ → Triple3}

variable {C : Cache Sphere} {a : Driver Sphere} {v : Trial P}

/-- Exactly the finite test on two entries of the shared cache. -/
def Pass (T ε : ℝ) (C : Cache Sphere) (v : Trial P) : Prop :=
  Bracket T ε ((1/2:ℝ)^P.bits) (left P.nodes v.2.2) (right P.nodes v.2.2)
    (C.read (siteLeft v)) (C.read (siteRight v))

theorem Accurate.sound (hC : Accurate P M e (pack (z 0) 0) C)
    (H : Run M e z) (hp : Pass T ε C v) :
    T ∈ lifetime M e z ∧ ‖orbit M e z T - projected M (C.read (siteLeft v))‖ < ε := by
  unfold Pass at hp
  exact hp.sound (s := Steps.center (width M e) v.1 v.2.1) H
    (hC.left_close H v ((edge_left _ _).trans hp.inside))
    (hC.right_close H v ((edge_right _ _).trans hp.inside))

/-- Any successful trial, including one at a binary, gives the required
physical position with restoration of the center of mass. -/
theorem physical (H : MaximalFlight M X V D f) (hi : Covers i X)
    (hC : Accurate P M (M.energyOf X V) (starting M X V i) C) (hp : Pass T ε C v) :
    T ∈ D ∧ ‖f T - roundedPosition M X V T (C.read (siteLeft v))‖ < ε := by
  obtain ⟨z,H',h₀⟩ := (hi.ready M V).run
  have h := H.unique (H'.maximal hi.ordinary)
  rw [starting,←h₀] at hC
  obtain ⟨ht,he⟩ := hC.sound H'.motion hp
  have hT : T ∈ D := by rwa [h.1]
  refine ⟨hT,?_⟩
  rw [h.2 hT,roundedPosition]
  change ‖restoreAt M X V T _ - restoreAt M X V T _‖ < ε
  rwa [restore_sub]

/-- Choose the trial before any errors are selected. The same location works
for all admissible tables and all admissible uses of those tables. -/
theorem uniform (H : Run M e z) (hc : Controlled M e z T b L)
    (hp : Fits P M e T ε b L) :
    ∃ v : Trial P, ∀ C, Accurate P M e (pack (z 0) 0) C → Pass T ε C v := by
  obtain ⟨s,hs,hs',h₁,h₂⟩ := hc.target
  obtain ⟨back,m,u,hm,hu,he⟩ := locate (width_pos M e) hs'
  obtain ⟨k,hk,hl,hr,hw,hi⟩ := neighbours hu hp.pos hp.fine.small
  have ha : refocus M e z (Steps.center (width M e) back m) u = globe M e z s := by
    rw [refocus,he]
  rw [←ha] at hs h₁ h₂
  have hj : m ≤ P.steps := by exact_mod_cast hm.trans hp.far
  let v : Trial P := (back,⟨m,Nat.lt_succ_of_le hj⟩,⟨k,Nat.lt_succ_of_le hk⟩)
  refine ⟨v,fun C hC => ?_⟩
  exact uniform_bracket H hp.fine h₁ h₂ hs hl hr hw hi
    (hC.left_close H v ((edge_left _ _).trans hi))
    (hC.right_close H v ((edge_right _ _).trans hi))

theorem prescribed (hi : Covers i X) (h : M.angular X V x y ≠ 0)
    (hp : Suitable P M X V x y i T ε) :
    ∃ v : Trial P, ∀ C, Accurate P M (M.energyOf X V) (starting M X V i) C →
      Pass T ε C v := by
  obtain ⟨z,H,h₀⟩ := (hi.ready M V).run
  have h' := uniform H.motion (controlled_start H h₀ h T) hp
  rw [h₀] at h'
  exact h'

end Shared
end Horizon

end ThreeBody.Space
