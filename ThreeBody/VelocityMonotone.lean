module

public import ThreeBody.VelocityClock

/-! # Comparing the velocity clock with physical time -/
@[expose] public section
noncomputable section
open Set Real Filter
open scoped Topology
namespace ThreeBody.Sundman.Arc

variable {C : Arc} {I W K D : ℝ → ℝ} {T e t s L : ℝ} {good : ℝ → Prop}

theorem reading_deriv (C : Arc) (hi : 0 < I t)
    (hI : HasDerivAt I (s*(2*D t)) t) (hD : HasDerivAt D (s*L) t) :
    HasDerivAt (fun a => C.reading (I a) (D a))
      (s*(1-C.change (√(I t)) (D t/√(I t)) L)) t := by
  have hp := C.speed
  have hr := sqrt_pos.mpr hi
  have hw : HasDerivAt (fun a => D a/√(I a))
      (s*(L-(D t/√(I t))^2)/√(I t)) t := by
    convert! hD.div (hI.sqrt hi.ne') hr.ne' using 1
    field_simp
  have ha := ((hw.div_const C.l).arctan.const_mul 2).const_sub π
  convert! (ha.const_mul (C.a/C.l)).sub (hD.div_const (C.l^2)) using 1
  generalize D t/√(I t) = w
  have h₀ : 0 < C.l^2+w^2 := by positivity
  unfold change
  field_simp
  ring

lemma reading_cont (C : Arc) {S : Set ℝ} (hi : ∀ u ∈ S, 0 < I u)
    (hI : ContinuousOn I S) (hD : ContinuousOn D S) :
    ContinuousOn (fun t => C.reading (I t) (D t)) S := by
  have hw := (hD.div hI.sqrt (fun t ht => (sqrt_pos.mpr (hi _ ht)).ne')).div_const C.l
  exact (continuousOn_const.mul (continuousOn_const.sub
    (continuousOn_const.mul (continuous_arctan.comp_continuousOn hw)))).sub (hD.div_const _)

variable (H : Approach T e good I W K)
include H

lemma estimate_cont (C : Arc) : ContinuousOn (C.estimate e I W) (Ico 0 T) :=
  continuousOn_id.add (C.reading_cont H.positive (H.size.mono Ico_subset_Icc_self)
    (H.rate.add (continuousOn_const.mul continuousOn_id)).neg)

lemma estimate_deriv (C : Arc) (ht : t ∈ Ioo 0 T) (hg : good t) :
    HasDerivAt (C.estimate e I W)
      (C.change (√(I t)) (-(W t+e*t)/√(I t)) (K t/2+e)) t := by
  have hh : HasDerivAt (fun a => -(W a+e*a)) (-1*(K t/2+e)) t := by
    simpa only [neg_one_mul,mul_one] using!
      ((H.rate_deriv _ ht hg).add ((hasDerivAt_id' t).const_mul e)).neg
  have hd := C.reading_deriv (H.positive _ (Ioo_subset_Ico_self ht))
    (D := fun a => -(W a+e*a)) (s := -1) (by
      convert! H.size_deriv _ ht hg using 1
      ring) hh
  convert! (hasDerivAt_id' t).add hd using 1
  ring

theorem estimate_mono (he : C.e ≤ e)
    (hk : ∀ a ∈ Ioo 0 T, good a → C.k ≤ (K a/2-e)*√(I a))
    (hs : ∀ a ∈ Ioo 0 T, good a → (W a+e*a)^2 ≤ I a*K a) :
    MonotoneOn (C.estimate e I W) (Ico 0 T) := by
  intro a ha b hb hab
  apply H.pieces.compare ha.1 hb.2.le hab ((estimate_cont H C).mono
    (fun _ h => ⟨ha.1.trans h.1,h.2.trans_lt hb.2⟩))
  intro t ht hg
  have h : t ∈ Ioo 0 T := ⟨ha.1.trans_lt ht.1,ht.2.trans hb.2⟩
  have hi := H.positive _ (Ioo_subset_Ico_self h)
  refine ⟨_,?_,estimate_deriv H C h hg⟩
  apply (C.change_nonneg (sqrt_pos.mpr hi) ?_ ?_).1
  · rw [div_pow,neg_sq,sq_sqrt hi.le,div_le_iff₀ hi]
    unfold Arc.e at he
    linarith only [hs t h hg,mul_le_mul_of_nonneg_right he hi.le]
  unfold Arc.e at he
  linarith only [hk t h hg,mul_le_mul_of_nonneg_right he (sqrt_nonneg (I t))]

end ThreeBody.Sundman.Arc
