module

public import ThreeBody.EqualUnits

/-! # Physical zero-energy ejections and changes of units -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Variational (independent)

open Shapes
namespace Uniform
variable {U : Units} {T S t : ℝ} {q v : ℝ → Bodies E}

/-- No assumption about energy, rank or angular momentum at the endpoints.
In the interior the three bodies form a genuine triangle. -/
structure Eject (M : Masses) (T : ℝ) (q v : ℝ → Bodies E) : Prop where
  time : 0 < T
  start : (q 0).1 = (q 0).2.1 ∧ (q 0).2.1 = (q 0).2.2
  positions : ContinuousOn q (Icc 0 T)
  rank : ∀ t ∈ Ioo 0 T, triangle (q t)
  speed : ∀ t ∈ Ioo 0 T, HasDerivAt q (v t) t
  newton : ∀ t ∈ Ioo 0 T, HasDerivAt v (M.accel (q t)) t
  zero : ∀ t ∈ Ioo 0 T, M.energyOf (q t) (v t) = 0

/-- The gaps lie on one line, with a zero gap allowed. -/
def lineup (Q : Bodies E) :=
  ∃ u : E, ∃ a b : ℝ, leftGap Q = a • u ∧ rightGap Q = b • u

lemma line_iff (Q : Bodies E) : lineup Q ↔ ¬triangle Q := by
  constructor
  · rintro ⟨u,a,b,ha,hb⟩ h
    simp only [triangle,independent,ha,hb,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq] at h
    linarith only [h]
  intro h
  obtain ⟨u,ha,hb⟩ := Variational.dependent_line h
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp ha
  obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp hb
  exact ⟨u,a,b,ha.symm,hb.symm⟩

lemma scale_deriv {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : ℝ → A} {u : A} {r : ℝ} (h : HasDerivAt f u (r*t)) :
    HasDerivAt (fun s => f (r*s)) (r • u) t := by
  simpa only [Function.comp_def,mul_one] using h.scomp t ((hasDerivAt_id' t).const_mul r)

lemma scale_interval {r : ℝ} (hr : 0 < r) (he : r*S = T) :
    MapsTo (fun x => r*x) (Icc 0 S) (Icc 0 T) :=
  fun _ hx => ⟨mul_nonneg hr.le hx.1,(mul_le_mul_of_nonneg_left hx.2 hr.le).trans_eq he⟩

lemma scale_inside {r : ℝ} (hr : 0 < r) (he : r*S = T) (ht : t ∈ Ioo 0 S) :
    r*t ∈ Ioo 0 T :=
  ⟨mul_pos hr ht.1,(mul_lt_mul_of_pos_left ht.2 hr).trans_eq he⟩

lemma Eject.rescale {M N : Masses} {r : ℝ} (H : Eject M T q v)
    (hr : 0 < r) (he : r*S = T)
    (ha : ∀ Q : Bodies E, N.accel Q = r^2 • M.accel Q)
    (hz : ∀ Q V : Bodies E, M.energyOf Q V = 0 → N.energyOf Q (r • V) = 0) :
    Eject N S (fun t => q (r*t)) (fun t => r • v (r*t)) := by
  refine ⟨pos_of_mul_pos_right (he.symm ▸ H.time : 0 < r*S) hr.le,
    by simpa only [mul_zero] using H.start,
    H.positions.comp (continuous_const.mul continuous_id).continuousOn (scale_interval hr he),
    fun _ ht => H.rank _ (scale_inside hr he ht),
    fun _ ht => scale_deriv (H.speed _ (scale_inside hr he ht)),?_,
    fun _ ht => hz _ _ (H.zero _ (scale_inside hr he ht))⟩
  intro t ht
  rw [ha,pow_two,mul_smul]
  exact (scale_deriv (H.newton _ (scale_inside hr he ht))).const_smul r

def standard (U : Units) (q : ℝ → Bodies E) (t : ℝ) := q (U.rate⁻¹*t)
def standardV (U : Units) (v : ℝ → Bodies E) (t : ℝ) := U.rate⁻¹ • v (U.rate⁻¹*t)

theorem Eject.normalize (H : Eject U.bodies T q v) :
    Eject reference (U.rate*T) (standard U q) (standardV U v) := by
  apply H.rescale (inv_pos.mpr U.rate_pos) (inv_mul_cancel_left₀ U.rate_pos.ne' T)
  · intro Q
    rw [U.accel,inv_pow,inv_smul_smul₀ (sq_pos_of_pos U.rate_pos).ne']
  exact fun Q V => (U.zero Q V).mp

theorem Eject.denormalize (H : Eject reference S q v) (U : Units) :
    Eject U.bodies (S/U.rate) (fun t => q (U.rate*t)) (fun t => U.rate • v (U.rate*t)) := by
  apply H.rescale U.rate_pos (mul_div_cancel₀ S U.rate_pos.ne') U.accel
  intro Q V h
  rw [U.energy,h,mul_zero]

end Uniform

end ThreeBody
