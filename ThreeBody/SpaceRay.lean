module

public import ThreeBody.SpaceSymmetry

/-! # The oriented collision ray recovered from the lifted momentum -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

def unitEdge (x : E) := ‖x‖⁻¹ • x
def ray (u : U) := unitEdge (Q u)

lemma Q_smul (a : ℝ) (u : U) : Q (a • u) = a^2 • Q u := by
  rw [Q,L_smul,L_smul_right,← mul_smul,pow_two,Q]

lemma Q_continuous : Continuous Q := by
  change Continuous (fun x => Lmap x x)
  exact Lmap.continuous.clm_apply continuous_id

lemma ray_eq (u : U) : ray u = (‖u‖^2)⁻¹ • Q u := by rw [ray,unitEdge,Q_norm]

lemma ray_norm {u : U} (hu : u ≠ 0) : ‖ray u‖ = 1 := by
  rw [ray_eq,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),Q_norm,
    inv_mul_cancel₀ (by positivity)]

lemma ray_continuous {u : U} (hu : u ≠ 0) : ContinuousAt ray u := by
  have hh : ‖Q u‖ ≠ 0 := by rw [Q_norm]; positivity
  exact (Q_continuous.continuousAt.norm.inv₀ hh).smul Q_continuous.continuousAt

lemma ray_smul {a : ℝ} (ha : a ≠ 0) (u : U) : ray (a • u) = ray u := by
  rw [ray_eq,ray_eq,Q_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_inv,
    smul_comm,mul_smul,smul_inv_smul₀ (pow_ne_zero 2 ha)]

lemma ray_turn (g : Turn) (u : U) : ray (turn g u) = ray u := by rw [ray,turn_Q,ray]

lemma ray_cancel {u v : U} (hu : 0 < ‖u‖^2)
    (he : ‖u‖^2 = ‖v‖^2) (hd : ray u = ray v) : Q u = Q v := by
  rw [ray_eq,ray_eq,← he] at hd
  exact smul_right_injective E (inv_ne_zero hu.ne') hd

lemma ray_slope {f : ℝ → U} {v : U} (h : HasDerivAt f v t) (ht : f t = 0) (hv : v ≠ 0) :
    Tendsto (fun s => ray (f s)) (𝓝[≠] t) (𝓝 (ray v)) := by
  refine ((ray_continuous hv).tendsto.comp (hasDerivAt_iff_tendsto_slope.mp h)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  change u ≠ t at hu
  rw [Function.comp_apply,slope_def_module,ht,sub_zero,ray_smul (inv_ne_zero (sub_ne_zero.mpr hu))]

lemma impact_ray {u : U} {w : U} {h : ℝ} (D : E) (hh : 0 < h) (hu : u = 0) :
    ray (X h D u w) = ray w := by
  subst u
  have hl : Lt 0 D = 0 := by
    change Ltmap 0 D = 0
    simp
  rw [X,hl,smul_zero,add_zero,ray_smul (by positivity : h/4 ≠ 0)]

end ThreeBody.Space
