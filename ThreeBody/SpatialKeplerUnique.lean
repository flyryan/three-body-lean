module

public import ThreeBody.SpatialKeplerIntegral

/-! # Uniqueness of a periodic limit without choosing a period -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Scattering
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R : ℝ} {n i : ℕ}

variable {X : Type} [NormedAddCommGroup X] {F G H : ℝ → X}

lemma periodic_zero (hp : Function.Periodic F T) (ht : 0 < T)
    (h : Tendsto F atTop (𝓝 0)) (t : ℝ) : F t = 0 := by
  have ha : Tendsto (fun n : ℕ => t + n • T) atTop atTop := by
    simp only [nsmul_eq_mul]
    exact tendsto_atTop_add_const_left atTop t (tendsto_natCast_atTop_atTop.atTop_mul_const ht)
  have hb : Tendsto (fun _ : ℕ => F t) atTop (𝓝 0) := by
    simpa only [Function.comp_def,show ∀ n : ℕ, F (t+n • T) = F t from
      fun n => hp.nsmul n t] using h.comp ha
  exact tendsto_nhds_unique tendsto_const_nhds hb

/-- Two periodic motions whose difference tends to zero agree at every
time. Their periods need not be equal or even known in advance. -/
theorem periodic_unique (p : Function.Periodic F T) (q : Function.Periodic G S)
    (ht : 0 < T) (hs : 0 < S) (h : Tendsto (fun t => F t-G t) atTop (𝓝 0)) : F = G := by
  have r : Function.Periodic G T := by
    have ee : Tendsto (fun t => G (t+T)-G t) atTop (𝓝 0) := by
      have hh := h.sub (h.comp (tendsto_atTop_add_const_right atTop T tendsto_id))
      rw [sub_zero] at hh
      refine hh.congr' (Eventually.of_forall fun t => ?_)
      change F t-G t-(F (t+T)-G (t+T)) = _
      rw [p t]
      abel_nf
    have pp : Function.Periodic (fun t => G (t+T)-G t) S := by
      intro t
      dsimp only
      rw [add_right_comm t S T,q (t+T),q t]
    exact fun t => sub_eq_zero.mp (periodic_zero pp hs ee t)
  have pp : Function.Periodic (fun t => F t-G t) T := by
    intro t
    dsimp only
    rw [p t,r t]
  exact funext fun t => sub_eq_zero.mp (periodic_zero pp ht h t)

end Tidal.Scattering

end ThreeBody.Space
