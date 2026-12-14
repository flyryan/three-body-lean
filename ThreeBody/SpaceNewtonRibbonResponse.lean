module

public import ThreeBody.SpaceNewtonRibbonFence

/-! # Comparison with the physical field, with simultaneous changes to all three gravity parameters -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon
open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U V : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}
variable {C : Setup} {r₀ : ℚ}

lemma Sheet.growth_eq (hl : C.model.Matches M₀) (g : Sheet) :
    (g.growth C:ℝ) = (g.long C.size:ℝ)^2 *
      Tight.growth M₀ (g.optics.1.guard C.size)
        (g.optics.2.1.guard C.size) (g.optics.2.2.guard C.size) := by
  simp only [growth,Tight.growth,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_div,
    Rat.cast_add,Rat.cast_max,hl.1,hl.2.1,hl.2.2]

namespace Sheet.Fence

variable (hg : g.Fence C r₀) (hl : C.model.Matches M₀) (hn : Tight.Nearby C.model C.perturb M)

include hg hl
lemma influence (hx : |x| ≤ 1) (ht : |t| ≤ 1)
    (hp : ‖P - g.run C.size x t‖ ≤ (r₀:ℝ)) :
    (timeValue C.size g.span x)^2 * ‖M₀.accel P - M₀.accel (g.run C.size x t)‖ ≤
      (g.growth C:ℝ) * ‖P-g.run C.size x t‖ := by
  have hs := hg.guards hx ht
  rw [growth_eq hl, mul_assoc]
  have hm := pow_le_pow_left₀ (hg.span_pos hx).le (hg.clock hx).2 2
  refine (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans ?_
  exact mul_le_mul_of_nonneg_left (Tight.accel_response M₀
    (hg.away.trans_le (hg.guard .ab)) (hg.away.trans_le (hg.guard .bc))
    (hg.away.trans_le (hg.guard .ac)) (hs.transfer hp) (hs.relax hg.radius)) (sq_nonneg _)

lemma residual (hx : |x| ≤ 1) (ht : |t| ≤ 1) :
    ‖(timeValue C.size g.span x)^2 • M₀.accel (g.run C.size x t) - g.bend C.size x t‖ ≤
      3*(g.layout.error C.size:ℝ) +
        C.model.total * (charge (g.layout.error C.size) C.away:ℝ) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (gravity M₀ (g.drive C.size x t)) _).trans ?_
  rw [add_comm _ (C.model.total * _ : ℝ)]
  refine add_le_add ?_ (g.linear_cost hg.size hl hg.bits hg.test hx ht)
  rw [hl.sum]
  have hh := gravity_lip M₀ (hg.force hx ht)
  rw [gravity_smul] at hh
  exact hh

include hn
theorem response (hx : |x| ≤ 1) (ht : |t| ≤ 1) (hp : ‖P - g.run C.size x t‖ ≤ (r₀:ℝ)) :
    ‖(timeValue C.size g.span x)^2 • M.accel P - g.bend C.size x t‖ ≤
      (g.noise C:ℝ) + g.growth C * ‖P - g.run C.size x t‖ := by
  let h := timeValue C.size g.span x
  have hs := hn.accel hl hg.away (hg.apart hx ht hp)
  have hm : h^2 ≤ 1 := by
    simpa only [sq_abs] using pow_le_one₀ (abs_nonneg _) (timeValue_cost _ hg.size hg.small hx) (n:=2)
  have hq := (mul_le_of_le_one_left (norm_nonneg _) hm).trans hs
  refine (norm_sub_le_norm_sub_add_norm_sub _ (h^2 • M₀.accel P) _).trans ?_
  refine le_trans (add_le_add le_rfl
    (norm_sub_le_norm_sub_add_norm_sub _ (h^2 • M₀.accel (g.run C.size x t)) _)) ?_
  dsimp only [h] at *
  rw [← smul_sub,← smul_sub,norm_smul,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  simp only [noise,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_div,Rat.cast_pow]
  linarith only [hq,hg.residual hl hx ht,hg.influence hl hx ht hp]

theorem derivatives (H : Dynamics M F) (hx : |x| ≤ 1) (ht : |t| ≤ 1)
    (hp : ‖positionError F (g.run C.size x) s (timeValue C.size g.span x) t‖ ≤ (r₀:ℝ)) :
    let h := timeValue C.size g.span x
    let f := positionError F (g.run C.size x) s h
    let v := velocityError F (g.speed C.size x) s h
    let w := forceError M F (g.bend C.size x) s h
    HasDerivAt f (v t) t ∧ HasDerivAt v (w t) t ∧
      ‖w t‖ ≤ (g.noise C:ℝ) + g.growth C * ‖f t‖ := by
  obtain ⟨hq,hv⟩ := H.laws _ ((hg.apart hx ht hp).ordinary hg.away)
  refine ⟨(hq.scomp t (aff_deriv _ _ _)).sub (atTime_deriv _ _ _ _),?_,hg.response hl hn hx ht hp⟩
  let h := timeValue C.size g.span x
  have ha := ((hv.scomp t (aff_deriv s h t)).const_smul h).sub
    (atTime_deriv C.size (nextTime g.position) x t)
  rw [smul_smul,← sq] at ha
  exact ha

end Sheet.Fence

end Ribbon

end Newton

end ThreeBody.Space
