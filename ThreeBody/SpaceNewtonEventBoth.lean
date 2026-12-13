module

public import ThreeBody.SpaceNewtonEventSeven
public import ThreeBody.SpaceNewtonEventSplit

/-! # The two counts agree for the seven-encounter physical initial conditions. -/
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

/-- One all-pair clearance check between consecutive proposals, plus
checks at both ends. These are separator times, not new trajectory inputs. -/
def stops (i : Fin (records.length+1)) : ℚ :=
  match i.val with
  | 0 => 0
  | 1 => 5/2
  | 2 => 7/2
  | 3 => 5
  | 4 => 8
  | 5 => 19/2
  | 6 => 11
  | _ => 12

def sevenCheck (gs : List Panel) : Option Box :=
  if splits records stops 12 gs then confirm gs else none

lemma sevenCheck_ok (hc : sevenCheck gs = some B₁) :
    splits records stops 12 gs = true ∧ confirm gs = some B₁ := by
  unfold sevenCheck at hc
  split at hc
  · exact ⟨by assumption,hc⟩
  contradiction

theorem seven_episodes (H : MaximalFlight Seven.masses Seven.initial (Seven.velocities 1) D F)
    (hc : sevenCheck gs = some B₁) :
    ∃ τ : Fin 7 → ℝ, Episodes F 0 12 records τ := by
  obtain ⟨hs,hq⟩ := sevenCheck_ok hc
  obtain ⟨he,ht⟩ := confirmed hq
  have hf : (problem 1).Flight (Enclosures.TestFlight.valid 1) D F :=
    (Enclosures.TestFlight.flight_iff _ _ _).mpr (by simpa using H)
  have hp := connected_count hf
    (show verify (problem 1) 12 (841/100000) (6/10^24) (4/10^23) gs = some B₁ from ht) he hs
  push_cast at hp
  exact hp

theorem seven_components (H : MaximalFlight Seven.masses Seven.initial (Seven.velocities 1) D F)
    (hc : sevenCheck gs = some B₁) :
    Set.ncard (connectedComponentIn (CloseTimes F 0 12) '' CloseTimes F 0 12) = 7 := by
  obtain ⟨_,he⟩ := seven_episodes H hc
  exact he.card

end Newton

end ThreeBody.Space
