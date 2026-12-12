module

public import ThreeBody.Frame

/-!
# Two-sided Riccati bounds without endpoint differentiability

For fixed vectors u,v and any real origin a, the barrier
(t-a)^2 Q(t; u,v) - (t-a) (|u|²+|v|²) is nonincreasing.
Move the origin to either endpoint only after using monotonicity.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

namespace Form
variable {R : ℝ → Form} {L : Form} {t : ℝ}

lemma Jet.pair (H : Jet R L t) {x y : ℝ → E} {v w : E}
    (hx : HasDerivAt x v t) (hy : HasDerivAt y w t) :
    HasDerivAt (fun s => (R s).Q (x s) (y s))
      (((R t).flow L).Q (x t) (y t) +
       2*(⟪(R t).X (x t) (y t),v⟫ + ⟪(R t).Y (x t) (y t),w⟫)) t := by
  convert! ((H.da.mul hx.norm_sq).add ((H.db.const_mul 2).mul
    (hx.inner ℝ hy))).add (H.dc.mul hy.norm_sq) using 1
  simp only [Q,X,Y,inner_add_left,real_inner_smul_left,real_inner_comm (y t) v]
  ring

lemma Jet.fixed (H : Jet R L t) (x y : E) :
    HasDerivAt (fun s => (R s).Q x y)
      (-(‖(R t).X x y‖^2 + ‖(R t).Y x y‖^2) - L.Q x y) t := by
  simpa only [flow_eval,inner_zero_right,add_zero,mul_zero] using
    H.pair (hasDerivAt_const t x) (hasDerivAt_const t y)

def barrier (R : ℝ → Form) (x y : E) (a t : ℝ) :=
  (t-a)^2 * (R t).Q x y - (t-a)*(‖x‖^2 + ‖y‖^2)

lemma Jet.barrier_deriv (H : Jet R L t) (x y : E) (a : ℝ) :
    HasDerivAt (barrier R x y a)
      (2*(t-a)*(R t).Q x y + (t-a)^2 *
        (-(‖(R t).X x y‖^2 + ‖(R t).Y x y‖^2) - L.Q x y) -
        (‖x‖^2 + ‖y‖^2)) t := by
  have h := (hasDerivAt_id' t).sub_const a
  convert! (((h.pow 2).mul (H.fixed x y)).sub (h.mul_const (‖x‖^2+‖y‖^2))) using 1
  norm_num

lemma origin_cont (R : ℝ → Form) (x y : E) (t : ℝ) :
    Continuous (fun a => barrier R x y a t) := by
  unfold barrier
  fun_prop

end Form

namespace Motion
variable [Nonempty ι] {D : Euler ι} {T : ℝ} {P : Path E} {J : ℝ → ℝ}
variable (H : Motion D T P) (V : Virial T P J) (U : Unaligned P T)
include H V U

lemma barrier_decreasing (x y : E) (a : ℝ) :
    AntitoneOn (Form.barrier P.tensor x y a) (Ioo 0 T) := by
  apply anti_open (fun t ht => (H.jet V U ht).barrier_deriv x y a)
  intro t _
  linarith only [(P.tensor t).square_bound (t-a) x y,
    mul_nonneg (sq_nonneg (t-a)) (D.force_nonneg (P.x t) (P.y t) x y)]

lemma upper {t : ℝ} (ht : t ∈ Ioo 0 T) (x y : E) :
    (P.tensor t).Q x y ≤ (‖x‖^2 + ‖y‖^2) / t := by
  have h : Form.barrier P.tensor x y 0 t ≤ 0 := by
    apply le_of_tendsto ((Form.origin_cont P.tensor x y t).continuousWithinAt
      (s := Ioi 0) (x := 0)).tendsto
    filter_upwards [Ioo_mem_nhdsGT ht.1] with a ha
    have h := H.barrier_decreasing V U x y a ⟨ha.1,ha.2.trans ht.2⟩ ht ha.2.le
    simpa only [Form.barrier,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero] using h
  rw [le_div_iff₀ ht.1]
  apply le_of_mul_le_mul_left _ ht.1
  simp only [Form.barrier,sub_zero] at h
  linarith only [h]

lemma lower {t : ℝ} (ht : t ∈ Ioo 0 T) (x y : E) :
    -(‖x‖^2 + ‖y‖^2)/(T-t) ≤ (P.tensor t).Q x y := by
  have h : 0 ≤ Form.barrier P.tensor x y T t := by
    apply ge_of_tendsto ((Form.origin_cont P.tensor x y t).continuousWithinAt
      (s := Iio T) (x := T)).tendsto
    filter_upwards [Ioo_mem_nhdsLT ht.2] with a ha
    have h := H.barrier_decreasing V U x y a ht ⟨ht.1.trans ha.1,ha.2⟩ ha.1.le
    simpa only [Form.barrier,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero] using h
  rw [div_le_iff₀ (sub_pos.mpr ht.2)]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht.2)
  unfold Form.barrier at h
  linarith only [h]

lemma value_self {t : ℝ} (ht : t ∈ Ioo 0 T) :
    (P.tensor t).Q (P.x t) (P.y t) = J t := by
  obtain ⟨hv,hw⟩ := H.rep V U ht
  rw [V.interior _ ht,Path.radial,hv,hw,Form.eval_inner]

end Motion
end ThreeBody
