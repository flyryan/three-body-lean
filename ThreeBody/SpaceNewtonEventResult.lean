module

public import ThreeBody.SpaceNewtonEventClosest

/-! # A point-input theorem for time twelve and the entire seven-approach history. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

variable {i₀ : Pair} {s₁ s₂ s₃ a₀ a₁ b₀ b₁ c₀ c₁ : ℝ} {U V₀ A₀ : ℝ → E} {W : ℝ → ℝ}

variable {g : Panel} {B₀ B₁ : Box} {L : Law} {p : Pair} {r : ℚ}

open Local
variable {b : Track} {f : Coeff} {lo hi : ℚ}

variable {m : Report} {ms : List Report} {gs : List Panel}

open Enclosures (Problem)
variable {P₀ : Problem} {h₀ : P₀.Valid} {T γ eQ eV : ℚ}

open Enclosures.TestFlight (problem)

/-- The complete conclusion refers only to the physical bodies, physical time,
and the rational output intervals. The panel representation is absent. -/
structure SevenResult (F : ℝ → Triple3) (b : Box) : Prop where
  flight : MaximalFlight Seven.masses Seven.initial (Seven.velocities 1) univ F
  separation : ∀ t ∈ Icc (0:ℝ) 12, Apart (F t) (841/100000)
  position : ‖F 12 - Search.realize b.q‖ < (6:ℝ)/10^24
  velocity : ‖deriv F 12 - Search.realize b.v‖ < (4:ℝ)/10^23
  visits : ∃ τ : Fin 7 → ℝ, Episodes F 0 12 records τ ∧ Closest F .bc (τ 4)
  components : Set.ncard (connectedComponentIn (CloseTimes F 0 12) '' CloseTimes F 0 12) = 7

theorem seven_result (H : MaximalFlight Seven.masses Seven.initial (Seven.velocities 1) univ F)
    (hc : sevenCheck gs = some B₁) : SevenResult F B₁ := by
  obtain ⟨hs,hq⟩ := sevenCheck_ok hc
  obtain ⟨_,hv⟩ := confirmed hq
  obtain ⟨hd,hx,hu⟩ := twelve_ok H hv
  have hf : (problem 1).Flight (Enclosures.TestFlight.valid 1) univ F :=
    (Enclosures.TestFlight.flight_iff _ _ _).mpr (by simpa using H)
  obtain ⟨τ,he⟩ := seven_episodes H hc
  have ha := fun j => verify_gate hf
    (show verify (problem 1) 12 (841/100000) (6/10^24) (4/10^23) gs = some B₁ from hv)
    ((of_decide_eq_true hs).2.2.1 j)
  have hl : Safe F 0 := by
    have hh := ha (0 : Fin 8)
    change Safe F ((0:ℚ):ℝ) at hh
    rwa [Rat.cast_zero] at hh
  have hr : Safe F 12 := by
    have hh := ha (7 : Fin 8)
    change Safe F ((12:ℚ):ℝ) at hh
    simpa using hh
  exact ⟨H,fun t ht => (hd t ht).2,hx,hu,⟨τ,he,closest he hl hr⟩,he.card⟩

/-- No assumed trajectory. An accepted polynomial list suffices for
existence and uniqueness of the physical flight and the reported results. -/
theorem seven_from_start (hc : sevenCheck gs = some B₁) :
    ∃! F, SevenResult F B₁ := by
  obtain ⟨f,_,H,_⟩ := Enclosures.TestFlight.at_twelve
  refine ⟨f,seven_result H hc,fun g hg => ?_⟩
  exact funext (fun t => (hg.flight.unique H).2 (mem_univ t))

end Newton

end ThreeBody.Space
