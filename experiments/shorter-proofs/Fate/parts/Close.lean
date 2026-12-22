/-! ## A bounded pair and a receding spectator -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Space.Tail
variable {f g : Scalar} {a b : ℝ}

lemma negligible (hg : Tendsto g atTop atTop) (hb : ∀ᶠ t in atTop, |f t| ≤ b) :
    Tendsto (fun t => f t/g t) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (hg.const_div_atTop b)
  filter_upwards [hg.eventually (eventually_gt_atTop 0),hb] with t ht h
  rwa [Real.norm_eq_abs,abs_div,abs_of_pos ht,div_le_div_iff_of_pos_right ht]

lemma shifts (hg : Tendsto g atTop atTop) (hb : ∀ᶠ t in atTop, |f t-g t| ≤ b) :
    Tendsto (fun t => f t/g t) atTop (𝓝 1) := by
  have h := (negligible (f := fun t => f t-g t) hg hb).add_const 1
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [hg.eventually (eventually_gt_atTop 0)] with t ht
  rw [sub_div,div_self ht.ne',sub_add_cancel]

lemma comparable (hg : Tendsto g atTop atTop) (ha : 0 < a)
    (h : Tendsto (fun t => f t/g t) atTop (𝓝 a)) : Tendsto f atTop atTop := by
  apply (h.pos_mul_atTop ha hg).congr'
  filter_upwards [hg.eventually (eventually_gt_atTop 0)] with t ht
  exact div_mul_cancel₀ _ ht.ne'

end ThreeBody.Space.Tail

namespace ThreeBody.Space.Binary.Path
open Tail
variable {P : Path} {t : ℝ}

def ρ (P : Path) (t : ℝ) := ‖P.Y t‖
def size (P : Path) (t : ℝ) := Real.sqrt (P.I t)
def κ (P : Path) := P.M.G * P.M.total
lemma κ_pos (P : Path) : 0 < P.κ := mul_pos P.M.grav P.M.total_pos

def sweep (P : Path) (t : ℝ) :=
  P.ρ t ^ 2 * ‖P.w t‖^2 - ⟪P.Y t,P.w t⟫^2

structure Close (P : Path) : Prop where
  laws : ∀ᶠ t in atTop, P.Around t
  tight : ∃ b > 0, ∀ᶠ t in atTop, P.r t ≤ b
  far : Tendsto P.ρ atTop atTop

lemma Close.pos (h : P.Close) : ∀ᶠ t in atTop, 0 < P.ρ t :=
  h.far.eventually (eventually_gt_atTop 0)

lemma Close.inner (h : P.Close) :
    Tendsto (fun t => P.r t/P.ρ t) atTop (𝓝 0) := by
  obtain ⟨b,_,hb⟩ := h.tight
  exact negligible h.far (b := b) (by simpa only [r,abs_norm] using hb)

lemma Close.shift (h : P.Close) (a : ℝ) :
    Tendsto (fun t => ‖P.Y t+a • P.X t‖ / P.ρ t) atTop (𝓝 1) := by
  obtain ⟨b,_,hb⟩ := h.tight
  apply shifts h.far (b := ‖a‖*b)
  filter_upwards [hb] with t ht
  refine (abs_norm_sub_norm_le _ (P.Y t)).trans ?_
  rw [add_sub_cancel_left,norm_smul]
  exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

lemma Close.left (h : P.Close) :
    Tendsto (fun t => P.ρ t * P.u t) atTop (𝓝 1) := by
  have y := (h.shift P.c).inv₀ one_ne_zero
  simp only [inv_div,inv_one] at y
  simpa only [Path.u,R,div_eq_mul_inv] using y

lemma Close.right (h : P.Close) :
    Tendsto (fun t => P.ρ t * P.z t) atTop (𝓝 1) := by
  have q : Tendsto (fun t => ‖P.S t‖ / P.ρ t) atTop (𝓝 1) := by
    simpa only [S,neg_smul,sub_eq_add_neg] using h.shift (-P.b)
  have y := q.inv₀ one_ne_zero
  simp only [inv_div,inv_one] at y
  simpa only [Path.z,div_eq_mul_inv] using y

lemma Close.distant (h : P.Close) :
    Tendsto P.U atTop (𝓝 0) := by
  have small {g : Tail.Scalar} (hg : Tendsto (fun t => P.ρ t*g t) atTop (𝓝 1)) :
      Tendsto g atTop (𝓝 0) := by
    apply (hg.div_atTop h.far).congr'
    filter_upwards [h.pos] with t ht
    exact mul_div_cancel_left₀ _ ht.ne'
  simpa only [Path.U,mul_zero,add_zero] using!
    (((small h.left).const_mul P.M.m₂).add ((small h.right).const_mul P.M.m₃)).const_mul
      (P.M.G*P.M.m₁)

lemma Close.scale (h : P.Close) :
    Tendsto (fun t => P.size t / P.ρ t) atTop (𝓝 (Real.sqrt P.ν)) := by
  have q := (((h.inner.pow 2).const_mul P.μ).add_const P.ν).sqrt
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_add] at q
  apply q.congr'
  filter_upwards [h.pos] with t ht
  show Real.sqrt _ = Real.sqrt (P.μ*(P.r t)^2+P.ν*(P.ρ t)^2)/P.ρ t
  rw [show P.μ*(P.r t/P.ρ t)^2+P.ν = (P.μ*(P.r t)^2+P.ν*(P.ρ t)^2)/(P.ρ t)^2 by field_simp]
  rw [Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq ht.le]

/-- The exterior acceleration has the monopole coefficient, even if
the bounded pair undergoes infinitely many collisions. -/
lemma Close.pull (h : P.Close) :
    Tendsto (fun t => P.ρ t*⟪P.Y t,P.Q t⟫) atTop (𝓝 (-P.κ)) := by
  have m : Tendsto (fun t => ⟪P.Y t,P.X t⟫ / P.ρ t^2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h.inner
    filter_upwards [h.pos] with t ht
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (sq_pos_of_pos ht)]
    calc
      _ ≤ P.ρ t * P.r t / P.ρ t^2 :=
        div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (sq_nonneg _)
      _ = _ := by field_simp
  have left := ((h.left.pow 3).mul ((m.const_mul P.c).const_add 1)).const_mul P.b
  have right := ((h.right.pow 3).mul ((m.const_mul P.b).const_sub 1)).const_mul P.c
  have z := (left.add right).const_mul (-P.κ)
  have sum : P.b+P.c = 1 := by
    rw [b,c,← add_div]
    exact div_self P.pair_pos.ne'
  simp only [one_pow,mul_zero,add_zero,sub_zero,mul_one,sum] at z
  apply z.congr'
  filter_upwards [h.pos] with t ht
  simp only [Q,R,S,inner_add_right,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,κ,neg_mul]
  rw [← show P.ρ t = ‖P.Y t‖ from rfl]
  field_simp

end ThreeBody.Space.Binary.Path
end
end
