module

public import ThreeBody.SpatialPositiveAccuracy
public import ThreeBody.SpatialPositiveEscape
public import ThreeBody.SpatialPositiveEarly
public import ThreeBody.RadialSeriesRefine

/-! # Exact scope of the rational time test -/
@[expose] public section
open Set Filter Real
open scoped Topology
namespace ThreeBody.Exact.Parameters
open ThreeBody.Space ThreeBody.Release

variable {p : Parameters} {Q V : Triple 3} {a b r T : ℚ} {n : ℕ}

open Horizon.PositiveTime
open Sundman.RadialSeries

theorem deficit_failure (h : Sundman.ordinary (embed Q))
    (he : 0 ≤ p.real.energyOf (embed Q) (embed V)) (hf : p.lacksSpeed Q V T = false) :
    directed T (p.relative Q V) < 0 ∧
    2*p.real.energyOf (embed Q) (embed V)*p.real.spread (embed Q)
      < (p.real.relative (embed Q) (embed V))^2 := by
  have hh := le_of_not_gt fun hh =>
    Bool.false_ne_true (hf.symm.trans ((lacksSpeed_iff h).mpr ⟨he,hh⟩))
  have hi := Sundman.size_pos p.real h
  have hk := Sundman.kappa_pos p.real
  have hp := guard_pos he hk hi
  rw [← p.relative_cast,← directed_cast] at hh
  have hr : directed T (p.relative Q V) < 0 := by
    by_contra! hg
    rw [min_eq_left (by exact_mod_cast hg),zero_pow (by decide)] at hh
    exact hp.not_ge hh
  rw [min_eq_right (by exact_mod_cast hr.le),← Rat.cast_pow,directed_sq,
    Rat.cast_pow,p.relative_cast] at hh
  exact ⟨hr,(lt_add_of_pos_right _ (by positivity)).trans_le hh⟩

/-- When the speed comparison does not rule out a collision, the finite
rational estimates detect every strict inequality against the exact clock.
This includes launches that never collide. -/
theorem early_iff (h : Sundman.ordinary (embed Q))
    (he : 0 ≤ p.real.energyOf (embed Q) (embed V)) (hf : p.lacksSpeed Q V T = false) :
    (∃ n, p.early Q V T n = true) ↔
      |(T:ℝ)| < initialTime (p.real.energyOf (embed Q) (embed V))
        (p.real.spread (embed Q)) |p.real.relative (embed Q) (embed V)| := by
  obtain ⟨hr,hb⟩ := deficit_failure h he hf
  have hz : p.relative Q V ≠ 0 := by
    intro hh
    simp [directed,hh] at hr
  have hp := (p.nonnegative_iff V h).mpr he
  have hh : ∀ n, (p.estimate Q V n:ℝ) ∈ Icc 0 (p.real.energyOf (embed Q) (embed V)) :=
    fun n => ⟨(estimate_ok h hp hz n).1,(estimate_ok h hp hz n).2.1⟩
  have hd : 0 < |p.real.relative (embed Q) (embed V)| := by
    rw [← p.relative_cast]
    exact abs_pos.mpr (by exact_mod_cast hz)
  have hk := initial_cut (t := |(T:ℝ)|) he (Sundman.size_pos p.real h) hd
    (by rwa [sq_abs]) hh (step_limit h he (belowCap h hb).le)
  rw [hk]
  apply exists_congr
  intro n
  rw [early,decide_eq_true_eq,and_iff_right hp,and_iff_right hr]
  rw [← Rat.cast_lt (K := ℝ)]
  simp only [lowerTime,clockMin_cast,Rat.cast_abs,relative_cast,size_cast]

end ThreeBody.Exact.Parameters
