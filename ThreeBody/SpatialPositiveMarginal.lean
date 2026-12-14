module

public import ThreeBody.SpatialPositiveThreshold
public import ThreeBody.SpatialPositiveComplete
public import ThreeBody.SpatialRadialCheck

/-! # Recognizing the speed boundary with exact rational arithmetic -/
@[expose] public section
open Set Filter Real
open scoped Topology
namespace ThreeBody.Exact.Parameters
open ThreeBody.Space ThreeBody.Release

variable {p : Parameters} {Q V : Triple 3} {a b r T : ℚ} {n : ℕ}

/-- A weak speed inequality. On the boundary a nonradial velocity
or a noncentral force suffices to rule out collapse. -/
def marginal (p : Parameters) (Q V : Triple 3) :=
  decide (p.energy Q V ≠ .lt ∧
    p.speedLevel Q V ((min 0 (p.relative Q V))^2) ≠ .lt ∧ p.atBound Q V = false)

theorem marginal_iff (h : Sundman.ordinary (embed Q)) :
    p.marginal Q V = true ↔
    0 ≤ p.real.energyOf (embed Q) (embed V) ∧
    (min 0 (p.real.relative (embed Q) (embed V)))^2 ≤
      Horizon.PositiveTime.guard (p.real.energyOf (embed Q) (embed V))
        (Sundman.kappa p.real) (p.real.spread (embed Q)) ∧
    ¬ Horizon.RadialTime.Aligned p.real (embed Q) (embed V) := by
  rw [marginal,decide_eq_true_eq,p.nonnegative_iff V h,(p.level_spec V _ h).2,
    Bool.eq_false_iff,ne_eq,p.atBound_iff V h]
  simp only [Rat.cast_pow,Rat.cast_min,Rat.cast_zero,relative_cast]

theorem marginal_all (h : Sundman.ordinary (embed Q))
    (ht : p.marginal Q V = true) {D : Set ℝ} {F : ℝ → Triple3}
    (H : MaximalFlight p.real (embed Q) (embed V) D F) : Ici 0 ⊆ D := by
  obtain ⟨he,hg,hn⟩ := (marginal_iff h).mp ht
  exact Horizon.PositiveTime.weak_deficit h he hg hn H

theorem speed_remaining (h : Sundman.ordinary (embed Q))
    (he : 0 ≤ p.real.energyOf (embed Q) (embed V))
    (hf : p.lacksSpeed Q V 0 = false) :
    p.real.relative (embed Q) (embed V) < 0 ∧
    2*p.real.energyOf (embed Q) (embed V)*p.real.spread (embed Q)
      < (p.real.relative (embed Q) (embed V))^2 := by
  obtain ⟨hr,hb⟩ := deficit_failure h he hf
  rw [directed,ite_eq_left le_rfl] at hr
  exact ⟨by rw [←p.relative_cast]; exact_mod_cast hr,hb⟩

end ThreeBody.Exact.Parameters
