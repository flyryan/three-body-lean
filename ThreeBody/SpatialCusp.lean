module

public import ThreeBody.SpatialBinaryStart

/-! # The two-thirds law forces a genuine cusp for each colliding body -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

variable {h v w : ℝ → E}

lemma singular_slope (hp : 0 < a) (hz : h t = 0)
    (hl : Tendsto (fun s => ‖h s‖^3 / (s-t)^2) (𝓝[≠] t) (𝓝 a)) :
    ¬DifferentiableAt ℝ h t := by
  intro hd
  have hh := (hd.hasDerivAt.tendsto_slope.norm.pow 2).mul
    (hd.continuousAt.norm.continuousWithinAt (s := {t}ᶜ)).tendsto
  have hj : Tendsto (fun s => ‖h s‖^3 / (s-t)^2) (𝓝[≠] t) (𝓝 0) := by
    rw [hz,norm_zero,mul_zero] at hh
    apply hh.congr'
    filter_upwards with s
    rw [slope_def_module,hz,sub_zero,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow]
    ring
  exact hp.ne (tendsto_nhds_unique hj hl)

lemma cusp (ha : 0 < a) (hb : 0 < b) (hp : 0 < c) (he : v t = w t)
    (hv : DifferentiableAt ℝ (fun s => a • v s + b • w s) t)
    (hl : Tendsto (fun s => ‖w s - v s‖^3 / (s-t)^2) (𝓝[≠] t) (𝓝 c)) :
    ¬DifferentiableAt ℝ v t ∧ ¬DifferentiableAt ℝ w t := by
  have hs := singular_slope (h := fun s => w s - v s) hp (sub_eq_zero.mpr he.symm) hl
  constructor
  · intro hd
    apply hs
    have hh : (fun s => w s - v s) =
        (fun s => b⁻¹ • ((a • v s + b • w s) - (a+b) • v s)) := by
      funext s
      rw [show a • v s + b • w s - (a+b) • v s = b • (w s - v s) by module,
        inv_smul_smul₀ hb.ne']
    rw [hh]
    exact (hv.sub (hd.const_smul (a+b))).const_smul b⁻¹
  intro hd
  apply hs
  have hh : (fun s => w s - v s) =
      (fun s => a⁻¹ • ((a+b) • w s - (a • v s + b • w s))) := by
    funext s
    rw [show (a+b) • w s - (a • v s + b • w s) = a • (w s - v s) by module,
      inv_smul_smul₀ ha.ne']
  rw [hh]
  exact ((hd.const_smul (a+b)).sub hv).const_smul a⁻¹

lemma pair_diff (G : Physical M e f t) (hd : DifferentiableAt ℝ h t)
    (he : ∀ s, M.total • M.center (f s) = a • v s + b • w s + c • h s) :
    DifferentiableAt ℝ (fun s => a • v s + b • w s) t := by
  have hh : (fun s => a • v s + b • w s) =
      fun s => M.total • M.center (f s) - c • h s := by
    funext s
    rw [he,add_sub_cancel_right]
  rw [hh]
  exact (G.center.const_smul M.total).sub (hd.const_smul c)

end ThreeBody.Space
