module

public import ThreeBody.WaveSevenResults
public import ThreeBody.WaveSevenExample

/-! # Correctness of the executable reader on arbitrary real launches -/
@[expose] public section
open ThreeBody.Space ThreeBody.Space.Tidal.Shooting.Wave
open Sparse Numerical ThreeBody.Space.Tidal.Shooting.Reduce
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
namespace ThreeBody.Space.Tidal.Shooting.Reduce.Seven

open Slow Enclosures
variable {p k : ℝ}

open _root_.ThreeBody.Space.Tidal.Shooting.Precise.Lookup
open _root_.ThreeBody.Space.Tidal.Shooting.Tilt (mass initial)
open _root_.ThreeBody.Space.Tidal.Shooting.Steps (minimum Hit)
open Set ThreeBody.Release

/-- The input center and absolute uncertainty are rational. Both actual
velocity components can vary independently over the entire proved ranges. -/
theorem verified {X Δ : ℚ} {o : Output}
    (h : lookup X Δ = some o) (hp : 1 ≤ p) (hu : p ≤ 1+3/10^10)
    (hk : |k-X| ≤ (Δ:ℝ)) :
    (∃ D f τ, MaximalFlight mass initial (Tilt.velocity p k) D f ∧ Correct o D f τ) ∧
    ∀ D f, MaximalFlight mass initial (Tilt.velocity p k) D f → ∃ τ, Correct o D f τ :=
  verifies (signal hp hu) h hk

/-- Numeric endpoints and uniqueness are certified simultaneously.
No extra test for positive separation is required when l is nonnegative. -/
theorem singleton {X Δ l r : ℚ} {n : ℕ}
    (h : check X Δ l r [n] = true) (hp : 1 ≤ p) (hu : p ≤ 1+3/10^10)
    (hk : |k-X| ≤ (Δ:ℝ)) {D : Set ℝ} {f : ℝ → Triple3}
    (hf : MaximalFlight mass initial (Tilt.velocity p k) D f) :
    minimum f ∈ Ioo (l:ℝ) (r:ℝ) ∧
    (∃! t, Hit f t) ∧
    (∀ t, Hit f t → t ∈ Icc ((dates n).1:ℝ) ((dates n).2:ℝ)) ∧
    (∀ t ≥ 0, t ∈ D ∧ (0 ≤ l → Sundman.ordinary (f t))) := by
  obtain ⟨o,hx,h₁,h₂,he⟩ := check_ok h
  obtain ⟨τ,hτ⟩ := (verified hx hp hu hk).2 _ _ hf
  have hc := hτ.unique n he
  have ht := hτ.covered _ ((hc _).mpr rfl)
  obtain ⟨i,hi,_,hd⟩ := ht
  rw [he,List.mem_singleton] at hi
  subst i
  refine ⟨⟨lt_of_lt_of_le (by exact_mod_cast h₁) hτ.enclosed.1,
    lt_of_le_of_lt hτ.enclosed.2 (by exact_mod_cast h₂)⟩,⟨τ n,(hc _).mpr rfl,fun t => (hc t).mp⟩,
    fun t hh => (hc t).mp hh ▸ hd,?_⟩
  exact fun t hh => ⟨(hτ.future t hh).1,
    fun hl => (hτ.future t hh).2.2 (hl.trans_lt h₁)⟩

end ThreeBody.Space.Tidal.Shooting.Reduce.Seven
