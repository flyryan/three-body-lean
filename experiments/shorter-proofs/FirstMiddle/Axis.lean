module

public import FirstMiddle.Conservation

/-! # The shorter pair and the position of the third mass

Let x join bodies 2 and 3. The vector y from their barycenter to body 1
is multiplied by their combined mass. The Gram determinant measures the
squared area. Dividing by its square root removes the change of scale from
the two equations used in the comparison.
-/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace

namespace ThreeBody

lemma mono_closed {a b : ℝ} {f g : ℝ → ℝ} (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t) (hp : ∀ t ∈ Ioo a b, 0 ≤ g t) :
    MonotoneOn f (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
  · rw [interior_Icc]
    exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    exact fun t ht => (hd t ht).deriv.symm ▸ hp t ht

end ThreeBody

namespace ThreeBody.Axis
open ThreeBody.Uniform Sundman
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

def x (Q : Bodies E) := rightGap Q

def y (M : Masses) (Q : Bodies E) :=
  (M.m₂+M.m₃) • (Q.1-Q.2.1) - M.m₃ • x Q

def mass (M : Masses) := M.m₂*M.m₃*M.total/M.m₁

def area2 (a b : E) := ‖a‖^2*‖b‖^2-⟪a,b⟫^2
def shear (a b : E) := ⟪a,b⟫ / √(area2 a b)
def turn (a b v : E) := ‖a‖^2*⟪v,b⟫-⟪a,b⟫*⟪v,a⟫
def momentum (a b v : E) := turn a b v / √(area2 a b)

lemma mass_pos (M : Masses) : 0 < mass M :=
  div_pos (mul_pos (mul_pos M.h₂ M.h₃) M.total_pos) M.h₁

lemma y_eq (M : Masses) (Q : Bodies E) :
    y M Q = (-(M.m₂+M.m₃)) • leftGap Q - M.m₃ • rightGap Q := by
  unfold y x leftGap
  module

lemma area_scaling (M : Masses) (Q : Bodies E) : area2 (x Q) (y M Q) =
    (M.m₂+M.m₃)^2 * area2 (leftGap Q) (rightGap Q) := by
  rw [y_eq]
  simp only [area2,x,← real_inner_self_eq_norm_sq,
    inner_sub_right,inner_sub_left,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm (rightGap Q) (leftGap Q)]
  ring

lemma positive (M : Masses) (hq : triangle Q) : 0 < area2 (x Q) (y M Q) := by
  rw [area_scaling]
  exact mul_pos (sq_pos_of_pos (add_pos M.h₂ M.h₃)) hq

theorem projection (M : Masses) (Q : Bodies E) :
    2*⟪x Q,y M Q⟫ = (M.m₂+M.m₃)*(d12 Q-d13 Q) + (M.m₂-M.m₃)*d23 Q := by
  rw [y_eq,d12,d13,d23,← gap_sum,norm_add_sq_real]
  simp only [x,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm (rightGap Q) (leftGap Q)]
  unfold rightGap leftGap
  ring

theorem closer (h : M.m₂ ≤ M.m₃) (hp : 0 < ⟪x Q,y M Q⟫) :
    ‖Q.2.2-Q.1‖ < ‖Q.2.1-Q.1‖ := by
  have hh := projection M Q
  have hz : 0 ≤ d23 Q := sq_nonneg _
  have hs := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hz
  have hd : 0 < d12 Q-d13 Q := pos_of_mul_pos_right
    (show 0 < (M.m₂+M.m₃)*(d12 Q-d13 Q) by linarith only [hh,hp,hs])
    (add_pos M.h₂ M.h₃).le
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (sub_pos.mp hd)

/-! ## Velocity resolution at zero angular momentum -/

def Still (k : ℝ) (a b v w : E) :=
  ∀ u z, k*(⟪a,u⟫*⟪v,z⟫-⟪v,u⟫*⟪a,z⟫)+⟪b,u⟫*⟪w,z⟫-⟪w,u⟫*⟪b,z⟫ = 0

theorem weighted (h : ∀ u z, M.angular Q V u z = 0) :
    Still (mass M) (x Q) (y M Q) (x V) (y M V) := by
  intro u z
  have hv := h u z
  have h₁ := M.h₁
  have ht := M.total_pos
  simp only [Masses.angular,Masses.relative,components,Real.inner_apply] at hv
  simp only [mass,y,x,rightGap,inner_sub_left,real_inner_smul_left]
  field_simp at hv ⊢
  unfold Masses.total
  linear_combination (M.m₂+M.m₃) * hv

theorem resolution {a b v w : E} {k : ℝ} (hk : 0 < k) (h : 0 < area2 a b)
    (hs : Still k a b v w) :
    ∃ A B C : ℝ, v = A • a + B • b ∧ w = (k*B) • a + C • b := by
  -- The dual basis exists in the span of a and b, even in higher dimension.
  let l := (area2 a b)⁻¹ • (‖b‖^2 • a - ⟪a,b⟫ • b)
  let r := (area2 a b)⁻¹ • (‖a‖^2 • b - ⟪a,b⟫ • a)
  have hu : ⟪a,l⟫ = 1 ∧ ⟪b,l⟫ = 0 ∧ ⟪a,r⟫ = 0 ∧ ⟪b,r⟫ = 1 := by
    simp only [l,r,real_inner_smul_right,inner_sub_right,real_inner_self_eq_norm_sq,
      real_inner_comm a b]
    refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> unfold area2 <;> ring
  obtain ⟨ha,hb,hc,hd⟩ := hu
  have ht := hs l r
  rw [ha,hb,hc,hd] at ht
  have hw : ⟪w,l⟫ = k*⟪v,r⟫ := by linarith only [ht]
  refine ⟨⟪v,l⟫,⟪v,r⟫,⟪w,r⟫,?_,?_⟩
  · apply ext_inner_right ℝ
    intro z
    have hz := hs l z
    rw [ha,hb,hw] at hz
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    apply mul_left_cancel₀ hk.ne'
    linarith only [hz]
  apply ext_inner_right ℝ
  intro z
  have hz := hs r z
  rw [hc,hd] at hz
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  linarith only [hz]

theorem resolved (hq : triangle Q) (h : ∀ u z, M.angular Q V u z = 0) :
    ∃ A B C : ℝ, x V = A • x Q + B • y M Q ∧
      y M V = (mass M * B) • x Q + C • y M Q :=
  resolution (mass_pos M) (positive M hq) (weighted h)

def force (M : Masses) (Q : Bodies E) :=
  M.G*M.m₁/(M.m₂+M.m₃) * ((‖Q.2.2-Q.1‖^3)⁻¹-(‖Q.2.1-Q.1‖^3)⁻¹)

def along (M : Masses) (Q : Bodies E) :=
  -M.G*((M.m₂+M.m₃)*(‖x Q‖^3)⁻¹+
    M.m₁/(M.m₂+M.m₃)*(M.m₂*(‖Q.2.2-Q.1‖^3)⁻¹+M.m₃*(‖Q.2.1-Q.1‖^3)⁻¹))

theorem accel (M : Masses) (Q : Bodies E) :
    x (M.accel Q) = along M Q • x Q + force M Q • y M Q := by
  have h := add_pos M.h₂ M.h₃
  unfold along force y x rightGap Masses.accel pull
  match_scalars <;> field_simp <;> ring

theorem force_pos (h : M.m₂ ≤ M.m₃) (hq : triangle Q)
    (hp : 0 < ⟪x Q,y M Q⟫) : 0 < force M Q := by
  have ht := div_pos (mul_pos M.grav M.h₁) (add_pos M.h₂ M.h₃)
  obtain ⟨_,_,hh⟩ := lengths (ordinary_triangle M hq)
  apply mul_pos ht
  apply sub_pos.mpr
  simpa only [one_div] using one_div_lt_one_div_of_lt (pow_pos hh 3)
    (pow_lt_pow_left₀ (closer h hp) hh.le (by decide : 3 ≠ 0))

/-! ## Differentiation of the two observables -/

section
variable {a b v : ℝ → E} {t k A B C D F : ℝ} {w : E}
variable (da : HasDerivAt a (v t) t) (db : HasDerivAt b w t)
variable (hv : v t = A • a t + B • b t)
variable (hw : w = (k*B) • a t + C • b t)
include da db hv hw

lemma area_deriv :
    HasDerivAt (fun s => area2 (a s) (b s)) (2*(A+C)*area2 (a t) (b t)) t := by
  convert! (da.norm_sq.mul db.norm_sq).sub ((da.inner ℝ db).pow 2) using 1
  simp only [area2,hv,hw,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_comm (b t) (a t)]
  ring

lemma root_deriv (h : 0 < area2 (a t) (b t)) :
    HasDerivAt (fun s => √(area2 (a s) (b s))) ((A+C)*√(area2 (a t) (b t))) t := by
  convert! (area_deriv da db hv hw).sqrt h.ne' using 1
  have := sqrt_pos.mpr h
  field_simp
  rw [sq_sqrt h.le]

lemma turn_deriv (dv : HasDerivAt v (D • a t+F • b t) t) :
    HasDerivAt (fun s => turn (a s) (b s) (v s))
      ((A+C)*turn (a t) (b t) (v t)+F*area2 (a t) (b t)) t := by
  convert! (da.norm_sq.mul (dv.inner ℝ db)).sub ((da.inner ℝ db).mul (dv.inner ℝ da))
    using 1
  simp only [turn,area2,hv,hw,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,← real_inner_self_eq_norm_sq,real_inner_comm (b t) (a t)]
  ring

theorem momentum_deriv (h : 0 < area2 (a t) (b t))
    (dv : HasDerivAt v (D • a t+F • b t) t) :
    HasDerivAt (fun s => momentum (a s) (b s) (v s)) (F*√(area2 (a t) (b t))) t := by
  have hp := sqrt_pos.mpr h
  convert! (turn_deriv da db hv hw dv).div (root_deriv da db hv hw h) hp.ne' using 1
  rw [sq_sqrt h.le]
  field_simp
  ring

theorem shear_deriv (h : 0 < area2 (a t) (b t)) :
    HasDerivAt (fun s => shear (a s) (b s))
      ((‖b t‖^2+k*‖a t‖^2)/area2 (a t) (b t) * momentum (a t) (b t) (v t)) t := by
  have hp := sqrt_pos.mpr h
  convert! (da.inner ℝ db).div (root_deriv da db hv hw h) hp.ne' using 1
  unfold momentum
  field_simp
  simp only [turn,area2,hv,hw,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_comm (b t) (a t)]
  ring

end

/-! ## The sign argument -/

section
variable {f g u v : ℝ → ℝ} {T t b : ℝ}

/-- If f starts above b and g starts nonnegative, the derivative signs
prevent f from decreasing below its initial value. -/
theorem barrier (cf : ContinuousOn f (Ico 0 T)) (cg : ContinuousOn g (Ico 0 T))
    (df : ∀ t ∈ Ioo 0 T, HasDerivAt f (u t) t)
    (dg : ∀ t ∈ Ioo 0 T, HasDerivAt g (v t) t)
    (hu : ∀ t ∈ Ioo 0 T, 0 ≤ g t → 0 ≤ u t)
    (hv : ∀ t ∈ Ioo 0 T, b < f t → 0 ≤ v t)
    (hf : b < f 0) (hg : 0 ≤ g 0) (ht : t ∈ Ico 0 T) : f 0 ≤ f t := by
  by_contra! hn
  obtain ⟨d,hd,hd'⟩ := exists_between (max_lt hf hn)
  have hc := cf.mono (show Icc 0 t ⊆ Ico 0 T from fun _ h =>
    ⟨h.1,h.2.trans_lt ht.2⟩)
  have hcomp := hc.lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc d
  obtain ⟨s,⟨hs,hs'⟩,hmin⟩ := hcomp.exists_isMinOn (f := id)
    ⟨t,right_mem_Icc.mpr ht.1,(le_max_right b (f t)).trans hd.le⟩ continuousOn_id
  change f s ≤ d at hs'
  have sub : Icc 0 s ⊆ Ico 0 T := fun _ h =>
    ⟨h.1,h.2.trans_lt (hs.2.trans_lt ht.2)⟩
  have sub' : Ioo 0 s ⊆ Ioo 0 T := fun _ h => ⟨h.1,h.2.trans (hs.2.trans_lt ht.2)⟩
  have hm : MonotoneOn g (Icc 0 s) := by
    apply mono_closed (cg.mono sub) (fun t ht => dg t (sub' ht))
    intro x hx
    apply hv x (sub' hx)
    have he : d < f x := by
      apply lt_of_not_ge
      intro hx'
      apply hx.2.not_ge
      exact hmin (show x ∈ Icc 0 t ∩ f ⁻¹' Iic d from
        ⟨⟨hx.1.le,hx.2.le.trans hs.2⟩,hx'⟩)
    exact ((le_max_left b (f t)).trans_lt hd).trans he
  have h₀ := left_mem_Icc.mpr hs.1
  have hm' := mono_closed (cf.mono sub) (fun t ht => df t (sub' ht))
    (fun t ht => hu t (sub' ht) (hg.trans (hm h₀ (Ioo_subset_Icc_self ht) ht.1.le)))
  exact hd'.not_ge ((hm' h₀ (right_mem_Icc.mpr hs.1) hs.1).trans hs')

end

def offset (M : Masses) (Q : Bodies E) := shear (x Q) (y M Q)
def impulse (M : Masses) (Q V : Bodies E) := momentum (x Q) (y M Q) (x V)
def slope (M : Masses) (Q V : Bodies E) :=
  (‖y M Q‖^2+mass M*‖x Q‖^2)/area2 (x Q) (y M Q)*impulse M Q V
def torque (M : Masses) (Q : Bodies E) := force M Q * √(area2 (x Q) (y M Q))

lemma axes_deriv (M : Masses) (h : HasDerivAt q Q t) :
    HasDerivAt (fun t => x (q t)) (x Q) t ∧ HasDerivAt (fun t => y M (q t)) (y M Q) t := by
  have h₁ : HasDerivAt (fun s => (q s).1) Q.1 t := h.fst
  have h₂ : HasDerivAt (fun s => (q s).2.1) Q.2.1 t := h.snd.fst
  have h₃ : HasDerivAt (fun s => (q s).2.2) Q.2.2 t := h.snd.snd
  exact ⟨h₃.sub h₂,((h₁.sub h₂).const_smul _).sub ((h₃.sub h₂).const_smul _)⟩

structure Segment (M : Masses) (T : ℝ) (q v : ℝ → Bodies E) : Prop where
  positions : ContinuousOn q (Ico 0 T)
  velocities : ContinuousOn v (Ico 0 T)
  rank : ∀ t ∈ Ico 0 T, triangle (q t)
  speed : ∀ t ∈ Ioo 0 T, HasDerivAt q (v t) t
  newton : ∀ t ∈ Ioo 0 T, HasDerivAt v (M.accel (q t)) t
  spin : ∀ t ∈ Ioo 0 T, ∀ u z, M.angular (q t) (v t) u z = 0

namespace Segment
variable (H : Segment M T q v)
include H

theorem continuous :
    ContinuousOn (fun s => offset M (q s)) (Ico 0 T) ∧
    ContinuousOn (fun s => impulse M (q s) (v s)) (Ico 0 T) := by
  have hq := H.positions
  have hv := H.velocities
  have hx : ContinuousOn (fun s => x (q s)) (Ico 0 T) :=
    hq.snd.snd.sub hq.snd.fst
  have hy : ContinuousOn (fun s => y M (q s)) (Ico 0 T) :=
    ((hq.fst.sub hq.snd.fst).const_smul _).sub (hx.const_smul _)
  have hd : ContinuousOn (fun s => x (v s)) (Ico 0 T) :=
    hv.snd.snd.sub hv.snd.fst
  have ha := (((hx.norm.pow 2).mul (hy.norm.pow 2)).sub
    ((hx.inner (𝕜 := ℝ) hy).pow 2)).sqrt
  have hn (s : ℝ) (hs : s ∈ Ico 0 T) := (sqrt_pos.mpr (positive M (H.rank s hs))).ne'
  have hh := ((hx.norm.pow 2).mul (hd.inner (𝕜 := ℝ) hy)).sub
    ((hx.inner (𝕜 := ℝ) hy).mul (hd.inner (𝕜 := ℝ) hx))
  exact ⟨(hx.inner (𝕜 := ℝ) hy).div ha hn,hh.div ha hn⟩

theorem equations (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => offset M (q s)) (slope M (q t) (v t)) t ∧
    HasDerivAt (fun s => impulse M (q s) (v s)) (torque M (q t)) t := by
  have h := H.rank t (Ioo_subset_Ico_self ht)
  obtain ⟨A,B,C,hv,hw⟩ := resolved h (H.spin t ht)
  obtain ⟨dx,dy⟩ := axes_deriv M (H.speed t ht)
  have dv := (axes_deriv M (H.newton t ht)).1
  rw [accel] at dv
  exact ⟨shear_deriv (v := fun s => x (v s)) dx dy hv hw (positive M h),
    momentum_deriv (v := fun s => x (v s)) dx dy hv hw (positive M h) dv⟩

end Segment

theorem slope_nonneg (hq : triangle Q) (hp : 0 ≤ impulse M Q V) :
    0 ≤ slope M Q V :=
  mul_nonneg (div_nonneg
    (add_nonneg (sq_nonneg _) (mul_nonneg (mass_pos M).le (sq_nonneg _)))
    (positive M hq).le) hp

theorem torque_nonneg (hm : M.m₂ ≤ M.m₃) (hq : triangle Q)
    (hf : 0 < offset M Q) : 0 ≤ torque M Q := by
  unfold offset shear at hf
  rw [lt_div_iff₀ (sqrt_pos.mpr (positive M hq)),zero_mul] at hf
  exact mul_nonneg (force_pos hm hq hf).le (sqrt_nonneg _)

/-- Preservation up to the first lineup needs no collision assumption. -/
theorem Segment.outward (H : Segment M T q v) (hm : M.m₂ ≤ M.m₃)
    (hf : 0 < offset M (q 0)) (hg : 0 ≤ impulse M (q 0) (v 0))
    (ht : t ∈ Ico 0 T) : offset M (q 0) ≤ offset M (q t) := by
  exact barrier H.continuous.1 H.continuous.2
    (fun _ hs => (H.equations hs).1) (fun _ hs => (H.equations hs).2)
    (fun _ hs => slope_nonneg (H.rank _ (Ioo_subset_Ico_self hs)))
    (fun _ hs => torque_nonneg hm (H.rank _ (Ioo_subset_Ico_self hs))) hf hg ht

end ThreeBody.Axis
