import FastLapCycle

/-! Arbitrarily short Kepler laps for the original field at any given level. -/
namespace Three.FastLap
noncomputable section
open Filter Topology Set PoleClock PoleEllipse PoleChart FastTurn


/-- A smaller open subset of the original chart. Only the admissible inner
energy is restricted. The physical total energy is unchanged. -/
def ceiling (p : Site) (c ε : ℝ) : ℝ := max 1 (2*Real.pi*p.κ/(ε*|c|))

def tight (p : Site) (c ε : ℝ) : Site :=
  {p with h := min p.h (-p.μ * ceiling p c ε ^ 2)}

variable {p : Site} {z : State} {c ε w : ℝ}

lemma shrink : (tight p c ε).O ⊆ p.O := by
  intro s h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans_le (min_le_left _ _)⟩

lemma short (j : c ≠ 0) (k : 0 < ε) (a : z ∈ (tight p c ε).O) (b : 0 < w)
    (e : energy p.κ z = -(w^2)/2) : |2*Real.pi*p.κ/w^3 / c| < ε := by
  have m : 1 ≤ ceiling p c ε := le_max_left _ _
  have o : p.μ * energy p.κ z < -p.μ * ceiling p c ε ^ 2 :=
    a.2.2.2.trans_le (min_le_right _ _)
  rw [e, neg_mul,←mul_neg] at o
  have i := (mul_lt_mul_iff_right₀ p.μ_pos).mp o
  have u : ceiling p c ε < w := by nlinarith
  have v : w ≤ w^3 := by nlinarith [mul_nonneg (sq_nonneg w) (show 0 ≤ w-1 by linarith)]
  have d := abs_pos.mpr j
  have f : 2*Real.pi*p.κ / (ε*|c|) < w^3 :=
    lt_of_le_of_lt (le_max_right _ _) (u.trans_le v)
  have r := p.κ_pos
  rw [abs_div,abs_of_pos (by positivity : 0 < 2*Real.pi*p.κ/w^3),
    div_lt_iff₀ d,div_lt_iff₀ (by positivity)]
  exact (div_lt_iff₀ (mul_pos k d)).mp f |>.trans_eq (mul_comm _ _)

theorem patch (j : c ≠ 0) (k : 0 < ε) (a : z ∈ (tight p c ε).O) :
    ∃ r : Lap p.O (K p.κ) z, |r.shift c r.period| < ε ∧ ∀ t, Same p.κ z (r.point t) := by
  have t : z ∈ p.O := shrink a
  have m : energy p.κ z < 0 := neg_of_mul_neg_right t.2.2.1 p.μ_pos.le
  obtain ⟨w,r,h,e,d,u⟩ := FastLap.cycle z p.κ_pos t.1 m (fun _ s => (Site.stable t s).2.2)
  refine ⟨r,?_,u⟩
  rw [Lap.shift,d]
  exact short j k a h e

end
end Three.FastLap
