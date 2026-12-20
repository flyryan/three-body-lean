module

public import Rotor.Direction

@[expose] public section
noncomputable section
namespace Rotor
open Set Filter Topology Tilt VelocityTriangle
open scoped Matrix
variable {ι : Type} {e : Fin 4 ≃ ι} {b : Bool} {m M : ι → ℝ}
  {q v : ℝ → Four.Row ι ℝ} {I : Set ℝ} {d f n X Y Z : V ℝ}
  {x y z r : Four.Row ι ℝ} {s t a w c J : ℝ}

/-- Componentwise integration at infinity. -/
lemma tail {F G : ℝ → V ℝ} (u : Tendsto F atTop (𝓝 X))
    (dv : ∀ᶠ t in atTop, HasDerivAt F (G t) t)
    (k : Tendsto (fun t=>t^2 • G t) atTop (𝓝 Y)) :
    Tendsto (fun t=>t • (F t-X)) atTop (𝓝 (-Y)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have h : ∀ᶠ t in atTop, HasDerivAt (fun s=>F s i)
      ((t^2 • G t) i/t/t) t := by
    filter_upwards [dv,eventually_gt_atTop (0:ℝ)] with t d e
    rw [Pi.smul_apply,smul_eq_mul,show t^2 * G t i/t/t=G t i by field_simp]
    exact hasDerivAt_pi.mp d i
  obtain ⟨b,u',k'⟩:=Horizon.first_tail h (tendsto_pi_nhds.mp k i)
  rw [tendsto_nhds_unique u' (tendsto_pi_nhds.mp u i)] at k'
  exact k'

variable (g : Frame e b r a w d f n)
  (l : Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 r))
  (p : ∀ᶠ t in atTop, HasDerivAt q (v t) t)
  (h : ∀ᶠ t in atTop, area e d (q t) (v t) = J) (j : J ≠ 0)
include g l p h j

lemma first_order :
    Tendsto (fun t=>t • (pole e d (q t)-n)) atTop (𝓝 ((J/w^2) • f)) := by
  have u:=pole_limit g l
  have i := (rate_limit g l h).smul (Harbor.limit_cross (tendsto_const_nhds (x:=d)) u)
  let F:=fun t=>pole e d (q t)
  let G:=fun t=>rate e d (q t) (v t) • (d ⨯₃ F t)
  have z : Tendsto (fun t=>t^2 • G t) atTop (𝓝 ((J/w^2) • (d ⨯₃ n))) := by
    simpa only [G,F,smul_smul] using i
  have dv : ∀ᶠ t in atTop,HasDerivAt F (G t) t := by
    filter_upwards [p,h] with t b m
    exact rotating b (by rw [m]; exact j)
  have w:=tail u dv z
  rw [←cross_anticomm n d,g.basis.orient,smul_neg,neg_neg] at w
  exact w

lemma height :
    Tendsto (fun t=>edge e (q t) ⬝ᵥ n) atTop (𝓝 (-J/w)) := by
  have H:=Harbor.limit_dot (first_order g l p h j) (tendsto_const_nhds (x:=f))
  rw [smul_dotProduct,g.basis.fn,smul_eq_mul,mul_one] at H
  have k:=(H.mul (radius_limit g l)).neg
  rw [show -(J/w^2*w)= -J/w by have:=g.speed; field_simp] at k
  apply k.congr'
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with t m t₀
  have nz:=(len_pos (blade_nonzero (e:=e) (y:=v t) (x:=q t) (d:=d)
    (by rw [m];exact j))).ne'
  have i : blade e d (q t) ⬝ᵥ f = -(edge e (q t) ⬝ᵥ n) := by
    rw [blade,dotProduct_comm (d ⨯₃ edge e (q t)),triple_product_permutation f,triple_product_permutation d,←cross_anticomm d f,
      g.basis.top,dotProduct_neg]
  simp only [smul_dotProduct,sub_dotProduct,g.basis.nf,sub_zero,pole,unit,
    i,smul_eq_mul]
  field_simp

end Rotor
