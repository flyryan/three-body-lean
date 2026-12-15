module

public import ThreeBody.SpatialTuneCalendar

/-! # Elapsed time per pass tends to the limiting orbital period -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Shooting.Slow
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt clearance Floor)
open RadialPhase (Leg Frequency Clock lenz pairing instant)
open Tilt (mass initial axis base normal)
variable {D D' : Set ℝ} {Q V P Z : Triple3} {f g : ℝ → Triple3}
  {x y w W U A B C : E} {L v l h θ : ℝ} {p q : ℝ}

namespace Sweep
variable (H : Sweep p k)

variable {P : ℝ → ℝ} {ω : ℝ}

/-- The same integer labeling works from release through the asymptotic regime,
up to one constant phase change. -/
lemma late_calendar (g : RadialPhase.Schedule H.f a ω θ P T b) :
    ∃ L, ∀ᶠ n : ℕ in atTop,
      |H.date n - (2*π/ω * ((n:ℝ)+1)+L)| * H.date n^2 ≤ b := by
  obtain ⟨u,hu⟩ := H.phase_shift g
  refine ⟨(u-θ)/ω,?_⟩
  filter_upwards [hu,H.increasing_time.eventually (eventually_ge_atTop T)] with n hn ht
  have hi := g.timing (H.date n) ht
  rw [hn,show (((n:ℝ)+1)*(2*π)+u-θ)/ω = 2*π/ω*((n:ℝ)+1)+(u-θ)/ω by ring] at hi
  exact hi

theorem period (g : RadialPhase.Schedule H.f a ω θ P T b) :
    Tendsto (fun n : ℕ => H.date n / ((n:ℝ)+1)) atTop (𝓝 (2*π/ω)) := by
  have ha : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  obtain ⟨L,hL⟩ := H.late_calendar g
  have hz : Tendsto (fun n : ℕ => (H.date n - (2*π/ω * ((n:ℝ)+1)+L))/((n:ℝ)+1))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (ha.const_div_atTop b)
    filter_upwards [hL,H.increasing_time.eventually (eventually_ge_atTop 1)] with n hn ht
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ ht)).trans hn
  have hh := ((hz.add (ha.const_div_atTop L))).add_const (2*π/ω)
  simp only [zero_add] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  have h : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

end Sweep

end Tidal.Shooting.Slow

end ThreeBody.Space
