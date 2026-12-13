module

public import ThreeBody.SpaceNewtonTightValid

/-! # Uniform force error including motion and all perturbed physical masses. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Tight
variable {i₀ i₁ j₀ j₁ q₀ q₁ q₂ q₃ q₄ C D₀ : ℝ}

open Local
variable {M₀ : Masses} {L : Law} {g : Panel} {δ ε γ eQ eV T : ℚ}
  {gs : List Panel} {ms : List Report} {B₀ B₁ : Box} {R : ℕ}
  {cuts : Fin (ms.length+1) → ℚ} {ws : Fin ms.length → Surface.Ports}

variable {a b c l r : ℝ}

variable (hg : Valid L δ B₀ g) (hl : L.Matches M₀) (hn : Nearby L δ M)

include hg
lemma Valid.apart (hx : x ∈ Icc (0:ℝ) 1) (hp : ‖P - g.path x‖ ≤ (g.dq:ℝ)) :
    Apart P g.gap := (hg.margin hx).move hp

include hl
lemma Valid.sensitivity (hx : x ∈ Icc (0:ℝ) 1) (hp : ‖P - g.path x‖ ≤ (g.dq:ℝ)) :
    (g.span:ℝ)^2 * ‖M₀.accel P - M₀.accel (g.path x)‖ ≤
      (lipschitz L g (squares g):ℝ) * ‖P - g.path x‖ := by
  have ht := guarded hg.scale hg.clear hx
  rw [slope_eq hl,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (accel_response M₀ (guard_pos hg.gap _) (guard_pos hg.gap _) (guard_pos hg.gap _)
      (ht.transfer hp) (ht.relax (by exact_mod_cast hg.dq))) (sq_nonneg _)

include hn
theorem Valid.response (hx : x ∈ Icc (0:ℝ) 1) (hp : ‖P - g.path x‖ ≤ (g.dq:ℝ)) :
    ‖(g.span:ℝ)^2 • M.accel P - g.second x‖ ≤
      (error L δ g (squares g):ℝ) + lipschitz L g (squares g) * ‖P - g.path x‖ := by
  have hs := hn.accel hl (by exact_mod_cast hg.gap) (hg.apart hx hp)
  have he := hg.residual hl hx
  have hq := hg.sensitivity hl hx hp
  let t := (g.span:ℝ)^2
  refine (norm_sub_le_norm_sub_add_norm_sub _ (t • M₀.accel P) _).trans ?_
  refine le_trans (add_le_add le_rfl
    (norm_sub_le_norm_sub_add_norm_sub _ (t • M₀.accel (g.path x)) _)) ?_
  dsimp only [t]
  rw [←smul_sub,←smul_sub,norm_smul,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg (g.span:ℝ)),he,hq]

lemma Valid.derivatives (H : Dynamics M F) (hx : x ∈ Icc (0:ℝ) 1)
    (hp : ‖positionError F g.path B₀.time g.span x‖ ≤ (g.dq:ℝ)) :
    let f := positionError F g.path B₀.time g.span
    let v := velocityError F g.tangent B₀.time g.span
    let w := forceError M F g.second B₀.time g.span
    HasDerivAt f (v x) x ∧ HasDerivAt v (w x) x ∧
      ‖w x‖ ≤ (error L δ g (squares g):ℝ) + lipschitz L g (squares g) * ‖f x‖ := by
  obtain ⟨hq,hv⟩ := H.laws _ ((hg.apart hx hp).ordinary (by exact_mod_cast hg.gap))
  refine ⟨(hq.scomp x (aff_deriv _ _ _)).sub (curve_deriv _ _ _),?_,hg.response hl hn hx hp⟩
  have ha := ((hv.scomp x (aff_deriv (B₀.time:ℝ) g.span x)).const_smul (g.span:ℝ)).sub
    (curve_deriv g.scale (differentiate g.pos) x)
  rw [smul_smul,←sq] at ha
  exact ha

end Tight

end Newton

end ThreeBody.Space
