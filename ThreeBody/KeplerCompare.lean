module

public import ThreeBody.KeplerArc

/-! # A monotone comparison quantity for every approach to total collision

With t running backward from total collision, J is r² times the
time derivative of (I-r²)/r. It is continuous across any earlier binary
where the assumed radial momentum has a continuous extension.
-/
@[expose] public section
noncomputable section
open Set Real
namespace ThreeBody.Sundman.Arc

variable {C : Arc} {T e a b u v : ℝ} {good : ℝ → Prop} {I W K : ℝ → ℝ}

structure Reach (C : Arc) (T u : ℝ) : Prop where
  angle : u ∈ Ioo 0 (2*π)
  within : C.elapsed u ≤ T

lemma Reach.earlier (h : C.Reach T u) (hv : 0 < v) (hle : v ≤ u) : C.Reach T v := by
  have h' : v ∈ Ioo 0 (2*π) := ⟨hv,hle.trans_lt h.angle.2⟩
  exact ⟨h',(C.elapsed_strict.monotoneOn (Ioo_subset_Icc_self h')
    (Ioo_subset_Icc_self h.angle) hle).trans h.within⟩

lemma Reach.physical (h : C.Reach T u) : C.time T u ∈ Ico 0 T :=
  C.forward h.angle h.within

lemma Reach.interior (h : C.Reach T u) (hv : 0 < v) (hlt : v < u) :
    C.time T v ∈ Ioo 0 T := by
  have h' := h.earlier hv hlt.le
  exact ⟨sub_pos.mpr ((C.elapsed_strict (Ioo_subset_Icc_self h'.angle)
    (Ioo_subset_Icc_self h.angle) hlt).trans_le h.within),h'.physical.2⟩

lemma Reach.anti (h : C.Reach T b) (ha : 0 ≤ a) :
    StrictAntiOn (C.time T) (Icc a b) := by
  intro u hu v hv huv
  exact sub_lt_sub_left (C.elapsed_strict
    ⟨ha.trans hu.1,hu.2.trans h.angle.2.le⟩
    ⟨ha.trans hv.1,hv.2.trans h.angle.2.le⟩ huv) T

def J (C : Arc) (T e : ℝ) (I W : ℝ → ℝ) (u : ℝ) :=
  -(2*C.radius u*(W (C.time T u)+e*C.time T u) +
    (I (C.time T u)+C.radius u^2)*C.velocity u)

def excess (C : Arc) (T : ℝ) (I : ℝ → ℝ) (u : ℝ) :=
  I (C.time T u)/C.radius u - C.radius u

/-- The tangent line to k / √I evaluated at I = r². -/
lemma radial_tangent {i k r U : ℝ} (hi : 0 < i) (hk : 0 < k) (hr : 0 < r)
    (hU : k ≤ U * √i) :
    0 ≤ 2*r*U + (i+r^2)*(k/r^2) - 4*k := by
  have hs := Real.sqrt_pos.mpr hi
  have h := Sundman.tangent hk hs hr
  rw [Real.sq_sqrt hi.le] at h
  have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hs).mpr hU)
    (show 0 ≤ 2*r^3 by positivity)
  field_simp
  linarith only [h,hh]

variable (H : Approach T e good I W K)
include H

lemma J_cont (ha : 0 < a) (hb : C.Reach T b) :
    ContinuousOn (C.J T e I W) (Icc a b) := by
  have ht : MapsTo (C.time T) (Icc a b) (Ico 0 T) :=
    fun _ h => (hb.earlier (ha.trans_le h.1) h.2).physical
  have hw := H.rate.comp (C.time_cont T).continuousOn ht
  have hi := H.size.comp (C.time_cont T).continuousOn
    (ht.mono_right Ico_subset_Icc_self)
  have hv : ContinuousOn C.velocity (Icc a b) :=
    fun _ h => (C.velocity_cont (hb.earlier (ha.trans_le h.1) h.2).angle).continuousWithinAt
  have hc := C.radius_cont.continuousOn (s := Icc a b)
  exact (((continuousOn_const.mul hc).mul
    (hw.add (continuousOn_const.mul (C.time_cont T).continuousOn))).add
      ((hi.add (hc.pow 2)).mul hv)).neg

lemma J_deriv (hu : u ∈ Ioo 0 (2*π)) (ht : C.time T u ∈ Ioo 0 T)
    (hg : good (C.time T u)) :
    HasDerivAt (C.J T e I W)
      (C.radius u/C.l * (2*C.radius u*(K (C.time T u)/2+e)
       + (I (C.time T u)+C.radius u^2)*(C.k/C.radius u^2)
       - 2*C.radius u*C.velocity u^2)) u := by
  have dt := C.time_deriv T u
  have dr := C.radius_deriv hu
  have di := (H.size_deriv _ ht hg).comp u dt
  have dw := (H.rate_deriv _ ht hg).comp u dt
  have df := (((dr.const_mul 2).mul (dw.add (dt.const_mul e))).add
    ((di.add (dr.pow 2)).mul (C.velocity_deriv hu))).neg
  convert! df using 1
  simp only [Pi.add_apply,Pi.pow_apply,Function.comp_apply]
  ring

theorem J_mono (he : C.e ≤ e)
    (hk : ∀ t ∈ Ioo 0 T, good t → C.k ≤ (K t/2-e)*√(I t))
    (ha : 0 < a) (hb : C.Reach T b) (hab : a ≤ b) :
    C.J T e I W a ≤ C.J T e I W b := by
  apply H.pieces.reverse_compare hab (C.time_cont T).continuousOn (hb.anti ha.le)
    (fun _ h => (hb.earlier (ha.trans h.1) h.2).physical) (J_cont H ha hb)
  intro u hu hg
  have h := hb.earlier (ha.trans hu.1) hu.2.le
  have ht := hb.interior (ha.trans hu.1) hu.2
  have hr := C.radius_pos h.angle
  have hi := H.positive _ (Ioo_subset_Ico_self ht)
  have hj := radial_tangent hi C.k_pos hr (hk _ ht hg)
  refine ⟨_,mul_nonneg (div_pos hr C.speed).le ?_,J_deriv H h.angle ht hg⟩
  linarith only [hj,C.energy h.angle,mul_le_mul_of_nonneg_left he hr.le]

end ThreeBody.Sundman.Arc
