module

public import Rotor.Rotate

@[expose] public section
noncomputable section
namespace Rotor
open Set Filter Topology Tilt VelocityTriangle
open scoped Matrix
variable {ι : Type} {e : Fin 4 ≃ ι} {b : Bool} {m M : ι → ℝ}
  {q v : ℝ → Four.Row ι ℝ} {I : Set ℝ} {d f n X Y Z : V ℝ}
  {x y z r : Four.Row ι ℝ} {s t a w c h J : ℝ}

lemma scale_unit (y : V ℝ) (k : 0<c) : unit (c • y) = unit y := by
  rw [unit,unit,Horizon.norm_scale _ k,smul_smul,mul_inv_rev, mul_assoc,inv_mul_cancel₀ k.ne',
    mul_one]

lemma blade_limit (g : Frame e b r a w d f n)
    (p : Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 r)) :
    Tendsto (fun t=>t⁻¹ • blade e d (q t)) atTop (𝓝 (w • n)) := by
  have i:=Harbor.limit_cross (tendsto_const_nhds (x:=d))
    ((tendsto_pi_nhds.mp p (e 2)).sub (tendsto_pi_nhds.mp p (e 0)))
  rw [←g.reach]
  simpa only [edge,blade,Pi.smul_apply,←smul_sub,map_smul] using i

lemma radius_limit (g : Frame e b r a w d f n)
    (p : Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 r)) :
    Tendsto (fun t=>t⁻¹ * len (blade e d (q t))) atTop (𝓝 w) := by
  have u:=blade_limit g p
  have h: Tendsto (fun t=>len (t⁻¹ • blade e d (q t))) atTop (𝓝 w) := by
    simpa only [len,root_real,smul_dotProduct,dotProduct_smul,smul_eq_mul,g.basis.nn,mul_one,
      Real.sqrt_mul_self g.speed.le] using (Harbor.limit_dot u u).sqrt
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t v
  exact Horizon.norm_scale _ (inv_pos.mpr v)

lemma pole_limit (g : Frame e b r a w d f n)
    (p : Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 r)) :
    Tendsto (fun t=>pole e d (q t)) atTop (𝓝 n) := by
  have v:=((radius_limit g p).inv₀ g.speed.ne').smul (blade_limit g p)
  rw [inv_smul_smul₀ g.speed.ne'] at v
  apply v.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t i
  rw [←Horizon.norm_scale _ (inv_pos.mpr i)]
  exact scale_unit _ (inv_pos.mpr i)

lemma rate_limit (g : Frame e b r a w d f n)
    (p : Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 r))
    (h : ∀ᶠ t in atTop, area e d (q t) (v t) = J) :
    Tendsto (fun t=>t^2 * rate e d (q t) (v t)) atTop (𝓝 (J/w^2)) := by
  have a: Tendsto (fun _ : ℝ => J) atTop (𝓝 J):=tendsto_const_nhds
  apply (a.div ((radius_limit g p).pow 2) (pow_ne_zero _ g.speed.ne')).congr'
  filter_upwards [h] with t i
  simp only [Pi.div_apply]
  rw [rate, i, mul_pow, len_sq, inv_pow, div_eq_mul_inv J, mul_inv_rev, inv_inv,
    div_eq_mul_inv]
  ring

end Rotor
