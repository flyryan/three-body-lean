module

public import Harbor.Tide
public import Harbor.Length

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
def radius (z : ℝ→V ℝ) (t : ℝ) := len (z t)
def radial (z w : ℝ→V ℝ) (t : ℝ) := (z t ⬝ᵥ w t) / radius z t
def energy (w : ℝ→V ℝ) (r : ℝ→ℝ) (c t : ℝ) := w t ⬝ᵥ w t - 2*c/r t

structure Duo (c : ℝ) (z w g f : ℝ→V ℝ) : Prop where
  mass : 0<c
  pos : ∀ᶠ t in atTop, 0 < radius z t
  little : Tendsto (fun t=>radius z t/t) atTop (𝓝 0)
  law : ∀ᶠ t in atTop, HasDerivAt z (w t) t ∧ HasDerivAt w (g t) t
  gravity : ∀ᶠ t in atTop,g t = (-c / radius z t^3) • z t + f t
  tide : ∃ K:ℝ,0<K ∧ ∀ᶠ t in atTop,‖f t‖≤K*radius z t/t^3

lemma Pair.duo [Fintype ι] (a : Pair u i j) (p : Exterior m I q v u) :
    Duo (m i+m j) (edge q i j) (edge v i j) (edge (acc m q) i j)
      (fun t=>residual m u i j (q t)) where
  mass := add_pos (p.run.mass _) (p.run.mass _)
  pos := by
    filter_upwards [p.late] with t e
    exact len_pos (sub_ne_zero.mpr (p.run.apart t e j i a.apart.symm))
  little := by
    have e:=len_limit ((tendsto_pi_nhds.mp p.limit j).sub (tendsto_pi_nhds.mp p.limit i))
    rw [a.same,sub_self,show len (0:V ℝ) = 0 by simp [len,root_real]] at e
    refine e.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t h
    simp only [radius,edge,Pi.smul_apply,←smul_sub,Horizon.norm_scale _ (inv_pos.mpr h),
      div_eq_inv_mul]
  law := (p.edge i j).law
  gravity := Eventually.of_forall fun t=>a.central m (q t)
  tide := by
    obtain ⟨K,k,h⟩:=a.tide p
    refine ⟨K,k,?_⟩
    filter_upwards [h,eventually_gt_atTop (0:ℝ)] with t e b
    exact e.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_len _) k.le)
      (by positivity))

lemma radius_sq (z : ℝ→V ℝ) (t : ℝ) : radius z t^2=z t ⬝ᵥ z t := len_sq _

lemma radial_at (hz : HasDerivAt z (w t) t) (p : 0<radius z t) :
    HasDerivAt (radius z) (radial z w t) t := by
  have n:(z t ⬝ᵥ z t)≠0 := by rw [←radius_sq];positivity
  have e:=(pairing hz hz).sqrt n
  rw [dotProduct_comm (w t),←two_mul,←root_real] at e
  unfold radial radius
  simp_rw [len,root_real]
  rw [root_real,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at e
  exact e

end Harbor
