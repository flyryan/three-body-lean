module

public import ThreeBody.EscapeExample

/-! # Local families and the physical constant-energy surface -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {M : Masses} {E ε a b k d r : ℝ} {p z : Lift.Phase}

def LocalFamily : Prop :=
  ∀ d : ℝ, 0 < d → ∃ (p : Lift.Phase) (r : ℝ), 0 < r ∧ 0 < (Lift.root p).re ∧
    Lift.spin p = 0 ∧ Lift.defect p = 1 ∧ Lift.energy p < 0 ∧
    ∀ᶠ b in 𝓝 p, Lift.spin b = 0 → Lift.defect b = 1 →
      ∃ x u y v : ℝ → ℂ, Jacobi d (Lift.energy b) x u y v ∧
        x 0 = Lift.base b ∧ u 0 = Lift.velocity b ∧ y 0 = Lift.outer b ∧ v 0 = Lift.speed b ∧
        ∀ t, r ≤ ‖x t‖ ∧ r ≤ ‖y t - (1/2:ℝ) • x t‖ ∧ r ≤ ‖y t + (1/2:ℝ) • x t‖

abbrev Start := Bodies ℂ × Bodies ℂ

/-- The ordinary, centered, zero-angular-momentum surface at energy E. -/
def surface (M : Masses) (E : ℝ) : Set Start :=
  {P | Sundman.ordinary P.1 ∧ M.center P.1 = 0 ∧ M.center P.2 = 0 ∧
    M.energyOf P.1 P.2 = E ∧ ∀ i j, M.angular P.1 P.2 i j = 0}

/-- A single physical lower bound for all three inter-body distances. -/
def Floor (r : ℝ) (q : ℝ → Bodies ℂ) : Prop :=
  ∀ t, r ≤ ‖(q t).2.1 - (q t).1‖ ∧ r ≤ ‖(q t).2.2 - (q t).2.1‖ ∧
    r ≤ ‖(q t).2.2 - (q t).1‖

def Realized (M : Masses) (E ε r : ℝ) (P : Start) : Prop :=
  ∃ q w : ℝ → Bodies ℂ, q 0 = P.1 ∧ w 0 = P.2 ∧ Physical M E ε q w ∧ Floor r q

def OpenFamily (M : Masses) (E ε : ℝ) : Prop :=
  ∃ r > 0, ∃ O : Set Start, IsOpen O ∧ (O ∩ surface M E).Nonempty ∧
    ∀ P ∈ O ∩ surface M E, Realized M E ε r P

lemma Realized.on_surface {P : Start} (h : Realized M E ε r P) : P ∈ surface M E := by
  obtain ⟨q,w,hq,hw,H,_⟩ := h
  exact show Sundman.ordinary P.1 ∧ M.center P.1 = 0 ∧ M.center P.2 = 0 ∧
    M.energyOf P.1 P.2 = E ∧ ∀ i j, M.angular P.1 P.2 i j = 0 from by
      rw [← hq,← hw]
      exact ⟨H.ordinary 0,H.center 0,H.drift 0,H.energy 0,H.angular 0⟩

end ThreeBody.Release.Escape
