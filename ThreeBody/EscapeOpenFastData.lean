module

public import ThreeBody.EscapeOpen

/-! # Open families with limiting physical velocities at both ends -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {M : Masses} {E ε a b k d r : ℝ} {p z : Lift.Phase}

def LocalFastFamily : Prop :=
  ∀ d : ℝ, 0 < d → ∃ (p : Lift.Phase) (r : ℝ), 0 < r ∧ 0 < (Lift.root p).re ∧
    Lift.spin p = 0 ∧ Lift.defect p = 1 ∧ Lift.energy p < 0 ∧
    ∀ᶠ b in 𝓝 p, Lift.spin b = 0 → Lift.defect b = 1 →
      ∃ x u y v : ℝ → ℂ, Jacobi d (Lift.energy b) x u y v ∧
        x 0 = Lift.base b ∧ u 0 = Lift.velocity b ∧ y 0 = Lift.outer b ∧ v 0 = Lift.speed b ∧
        (∀ t, r ≤ ‖x t‖ ∧ r ≤ ‖y t - (1/2:ℝ) • x t‖ ∧ r ≤ ‖y t + (1/2:ℝ) • x t‖) ∧
        (∃ V : ℂ, 0 < V.im ∧ Tendsto v atTop (𝓝 V)) ∧
        (∃ W : ℂ, 0 < W.im ∧ Tendsto v atBot (𝓝 W))

/-- A positive limiting velocity in the same vertical direction at each
end means the third body arrives from below and leaves above. -/
def Ballistic (q w : ℝ → Bodies ℂ) (l : Filter ℝ) : Prop :=
  ∃ V : ℂ, 0 < V.im ∧ Tendsto (fun t => (w t).2.2) l (𝓝 V) ∧
    Tendsto (fun t => t⁻¹ • (q t).2.2) l (𝓝 V)

def FastRealized (M : Masses) (E ε r : ℝ) (P : Start) : Prop :=
  ∃ q w : ℝ → Bodies ℂ, q 0 = P.1 ∧ w 0 = P.2 ∧ Physical M E ε q w ∧
    Floor r q ∧ Ballistic q w atTop ∧ Ballistic q w atBot

def OpenFastFamily (M : Masses) (E ε : ℝ) : Prop :=
  ∃ r > 0, ∃ O : Set Start, IsOpen O ∧ (O ∩ surface M E).Nonempty ∧
    ∀ P ∈ O ∩ surface M E, FastRealized M E ε r P

theorem FastRealized.realized {P : Start} (H : FastRealized M E ε r P) :
    Realized M E ε r P := by
  obtain ⟨q,w,hq,hw,G,hf,_⟩ := H
  exact ⟨q,w,hq,hw,G,hf⟩

theorem OpenFastFamily.open_family (H : OpenFastFamily M E ε) : OpenFamily M E ε := by
  obtain ⟨r,hr,O,ho,hn,h⟩ := H
  exact ⟨r,hr,O,ho,hn,fun P hp => (h P hp).realized⟩

end ThreeBody.Release.Escape
