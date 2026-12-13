module

public import ThreeBody.SpaceNewtonEventCensus

/-! # Use the verified panel clearance to separate encounters in physical time. -/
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

/-- At least one certified panel covering r has all three gaps ≥ 3/5. -/
def gate (r : ℚ) : ℚ → List Panel → Bool
  | _, [] => false
  | t, g::gs =>
    if t ≤ r ∧ r ≤ t + g.span ∧ 3/5 ≤ g.gap then true
    else gate r (t + g.span) gs

def Safe (F : ℝ → Triple3) (t : ℝ) := ∀ p : Pair, 3/5 ≤ distance F p t

lemma safe_of_apart (ha : Apart (F t) d) (hd : 3/5 ≤ d) : Safe F t := by
  intro i
  cases i
  · exact hd.trans ha.1
  · exact hd.trans ha.2.1
  · exact hd.trans ha.2.2

theorem gate_ok (hl : L.Matches M) (H : MaximalFlight M Q V D F)
    (ha : At B₀ D F) (hw : walk L B₀ gs = some B₁)
    (hc : gate r B₀.time gs = true) : Safe F r := by
  induction gs generalizing B₀ with
  | nil => contradiction
  | cons g gs ih =>
    obtain ⟨hg,hw⟩ := walk_cons hw
    rw [gate] at hc
    split at hc
    next hh =>
      have hr : (r:ℝ) ∈ uIcc (B₀.time:ℝ) ((g.after B₀).time:ℝ) :=
        Icc_subset_uIcc ⟨by exact_mod_cast hh.1, by
          change (r:ℝ) ≤ ((B₀.time + g.span:ℚ):ℝ)
          exact_mod_cast hh.2.1⟩
      obtain ⟨x,hx,e⟩ := on_span hr
      have hb := (covers_flight hg hl H (ha.auxiliary H) hx).2.1
      rw [e] at hb
      exact safe_of_apart hb (by simpa using (Rat.cast_le (K := ℝ)).mpr hh.2.2)
    exact ih (at_next hl H ha hg) hw hc

theorem verify_gate (H : P₀.Flight h₀ D F)
    (hv : verify P₀ T γ eQ eV gs = some B₁) (hc : gate r 0 gs = true) :
    Safe F r := gate_ok (laws_match _) H (at_origin H) (verified hv).ok hc

lemma flight_distance (H : MaximalFlight M Q V D F) (ht : t ∈ D) (p : Pair) :
    ContinuousAt (distance F p) t := by
  have hc := (H.flight.laws _ ht).cont
  cases p
  · exact (hc.snd.fst.sub hc.fst).norm
  · exact (hc.snd.snd.sub hc.snd.fst).norm
  · exact (hc.snd.snd.sub hc.fst).norm

end Newton

end ThreeBody.Space
