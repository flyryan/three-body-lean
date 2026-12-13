module

public import ThreeBody.SpaceNewtonEventCensus

/-! # Seven labelled minima for the exact (3,4,5) spatial initial state. -/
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

/-- Proposed open intervals: time within 10⁻²⁰ and distance within 3·10⁻¹⁸.
The proposed numbers never enter the Newtonian dynamics test. -/
def record (i : Pair) (t d : ℕ) : Report :=
  ⟨i,((t:ℚ)-1)/10^20,((t:ℚ)+1)/10^20,((d:ℚ)-3)/10^18,((d:ℚ)+3)/10^18⟩

def records : List Report :=
  [record .bc 187934791576236995097 9704654227284321,
   record .ac 302421513567891894184 571448962833165672,
   record .bc 380051146803553811132 61151195567859599,
   record .ac 689769862437224373009 103244195385502553,
   record .bc 875977241514006864335 8528457156564883,
   record .ac 996282667856428653871 461677399588835071,
   record .bc 1161185225608743432757 165601587256027477]

theorem records_length : records.length = 7 := rfl

/-- Exact arithmetic decision on the supplied finite integer polynomials. -/
def confirm (gs : List Panel) : Option Box :=
  if count (origin (problem 1)) gs records then twelve gs else none

lemma confirmed (hc : confirm gs = some B₁) :
    count (origin (problem 1)) gs records = true ∧ twelve gs = some B₁ := by
  unfold confirm at hc
  split at hc
  · exact ⟨by assumption,hc⟩
  contradiction

theorem seven (H : MaximalFlight Seven.masses Seven.initial (Seven.velocities 1) D F)
    (hc : confirm gs = some B₁) :
    ∃ τ : Fin 7 → ℝ, Enumeration F 0 12 records τ := by
  obtain ⟨he,ht⟩ := confirmed hc
  have hf : (problem 1).Flight (Enclosures.TestFlight.valid 1) D F :=
    (Enclosures.TestFlight.flight_iff _ _ _).mpr (by simpa using H)
  have hs := exact_count hf
    (show verify (problem 1) 12 (841/100000) (6/10^24) (4/10^23) gs = some B₁ from ht) he
  push_cast at hs
  exact hs

theorem exactly_seven (H : MaximalFlight Seven.masses Seven.initial (Seven.velocities 1) D F)
    (hc : confirm gs = some B₁) :
    ∃ τ : Fin 7 → ℝ, StrictMono τ ∧
      (∀ j, (records.get j).Contains F (τ j)) ∧
      ∀ i t, Encounter F i t ↔ ∃ j, (records.get j).label = i ∧ τ j = t := by
  obtain ⟨τ,hτ⟩ := seven H hc
  exact ⟨τ,hτ.strict,hτ.bounds,hτ.exact_iff⟩

end Newton

end ThreeBody.Space
