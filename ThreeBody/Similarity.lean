module

public import ThreeBody.Rigidity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Newtonian similarities and the comparison of arcs with different clocks -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]
variable {a b : ℝ}

lemma map_accel (R : E ≃ₗᵢ[ℝ] E) {x : ℝ → E} {w : E} {t : ℝ}
    (h : HasDerivAt x w (b*t)) (a : ℝ) :
    HasDerivAt (fun s => a • R (x (b*s))) ((a*b) • R w) t := by
  have h1 := h.scomp t ((hasDerivAt_id' t).const_mul b)
  have h2 := R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h1
  simpa only [Function.comp_def,LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe,mul_one,map_smul,smul_smul] using! h2.const_smul a

namespace Euler
variable (D : Euler ι)

lemma sep_scale (R : E ≃ₗᵢ[ℝ] E) (ha : 0 < a) (x y : E) (i : ι) :
    D.sep (a • R x) (a • R y) i = a * D.sep x y i := by
  rw [sep,sep,smul_comm (D.z i) a,← smul_add, ← map_smul, ← map_add,norm_smul,
    Real.norm_eq_abs,abs_of_pos ha,R.norm_map]

lemma V_scale (R : E ≃ₗᵢ[ℝ] E) (ha : 0 < a) (x y : E) :
    D.V (a • R x) (a • R y) = D.V x y / a := by
  unfold V
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  change D.c i / D.sep _ _ i = D.c i / D.sep x y i / a
  rw [D.sep_scale R ha]
  ring

lemma force_scale (R : E ≃ₗᵢ[ℝ] E) (ha : 0 < a) (x y : E) :
    D.force (a • R x) (a • R y) =
      ⟨(D.force x y).a / a^3,(D.force x y).b / a^3,(D.force x y).c / a^3⟩ := by
  simp only [force,lam,D.sep_scale R ha,mul_pow,Finset.sum_div]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

def Path.reframe (P : Path E) (R : E ≃ₗᵢ[ℝ] E) (a b : ℝ) : Path E :=
  ⟨fun t => a • R (P.x (b*t)), fun t => a • R (P.y (b*t)),
   fun t => (a*b) • R (P.v (b*t)), fun t => (a*b) • R (P.w (b*t))⟩

lemma Path.det_scale (P : Path E) (R : E ≃ₗᵢ[ℝ] E) (a b t : ℝ) :
    (P.reframe R a b).detGram t = a^4 * P.detGram (b*t) := by
  simp only [reframe,detGram,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,R.norm_map,
    real_inner_smul_left,real_inner_smul_right,R.inner_map_map]
  ring

end Euler

variable {D : Euler ι} {T S : ℝ} {P Q : Path E}

lemma Unaligned.reframe (U : Unaligned P S) (R : E ≃ₗᵢ[ℝ] E)
    (ha : 0 < a) (hb : 0 < b) (he : b*T = S) : Unaligned (P.reframe R a b) T := by
  intro t ht
  rw [Path.det_scale]
  exact mul_pos (by positivity) (U _ ⟨mul_pos hb ht.1,(mul_lt_mul_of_pos_left ht.2 hb).trans_eq he⟩)

lemma acceleration_scale (R : E ≃ₗᵢ[ℝ] E) (ha : 0 < a) (h : a^3*b^2 = 1)
    (p q : ℝ) (x y : E) :
    (a*b*b) • R (-(p • x + q • y)) =
    -((p/a^3) • (a • R x) + (q/a^3) • (a • R y)) := by
  simp only [map_neg,map_add,map_smul]
  match_scalars <;> field_simp <;> first | linear_combination -p*h | linear_combination -q*h

lemma Motion.reframe (H : Motion D S P) (R : E ≃ₗᵢ[ℝ] E)
    (ha : 0 < a) (hb : 0 < b) (he : b*T = S) (hlaw : a^3*b^2 = 1) :
    Motion D T (P.reframe R a b) := by
  have ht : 0 < T := pos_of_mul_pos_right (he.trans_gt H.time) hb.le
  have maps : MapsTo (fun t => b*t) (Icc 0 T) (Icc 0 S) :=
    fun _ hx => ⟨mul_nonneg hb.le hx.1, (mul_le_mul_of_nonneg_left hx.2 hb.le).trans_eq he⟩
  have hi (t : ℝ) (hx : t ∈ Ioo 0 T) : b*t ∈ Ioo 0 S :=
    ⟨mul_pos hb hx.1,(mul_lt_mul_of_pos_left hx.2 hb).trans_eq he⟩
  have hc {x : ℝ → E} (hc : ContinuousOn x (Icc 0 S)) :
      ContinuousOn (fun t => a • R (x (b*t))) (Icc 0 T) := by
    exact continuousOn_const.smul (R.continuous.comp_continuousOn
      (hc.comp (continuousOn_const.mul continuousOn_id) maps))
  refine ⟨ht,by simp [Path.reframe,H.x0],by simp [Path.reframe,H.y0],
    hc H.xc,hc H.yc,?_,fun t hx => map_accel R (H.dx _ (hi t hx)) a,
    fun t hx => map_accel R (H.dy _ (hi t hx)) a,?_,?_,?_⟩
  · intro t hx i
    change 0 < D.sep (a • R (P.x (b*t))) (a • R (P.y (b*t))) i
    rw [D.sep_scale R ha]
    exact mul_pos ha (H.reg _ (hi t hx) i)
  · intro t hx
    have hh := map_accel R (H.dv _ (hi t hx)) (a*b)
    simp only [Path.reframe,D.force_scale R ha,Form.X]
    rw [← acceleration_scale R ha hlaw]
    exact hh
  · intro t hx
    have hh := map_accel R (H.dw _ (hi t hx)) (a*b)
    simp only [Path.reframe,D.force_scale R ha,Form.Y]
    rw [← acceleration_scale R ha hlaw]
    exact hh
  · intro t hx
    simp only [Path.reframe,Path.energy2,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      R.norm_map,D.V_scale R ha]
    have hz := H.zero _ (hi t hx)
    unfold Path.energy2 at hz
    field_simp
    linear_combination a^3*b^2*hz + 2*D.V (P.x (b*t)) (P.y (b*t))*hlaw

lemma scale_exists {b : ℝ} (hb : 0 < b) : ∃ a : ℝ, 0 < a ∧ a^3*b^2 = 1 := by
  refine ⟨(1/b^2) ^ (1/3 : ℝ),by positivity,?_⟩
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num
  field_simp

/-- Meeting at the same labelled shape after an isometry and a positive dilation. -/
structure Meeting (P Q : Path E) (T S : ℝ) (R : E ≃ₗᵢ[ℝ] E) (s : ℝ) : Prop where
  pos : 0 < s
  hx : Q.x S = s • R (P.x T)
  hy : Q.y S = s • R (P.y T)

/-- All pair lengths agree up to the same constant spatial scale and the
corresponding Newtonian clock change. No condition on the final determinant. -/
theorem Motion.history [Nonempty ι] (H : Motion D T P) (G : Motion D S Q)
    (U : Unaligned P T) (Z : Unaligned Q S) {R : E ≃ₗᵢ[ℝ] E} {s : ℝ}
    (m : Meeting P Q T S R s) :
    S^2 = s^3*T^2 ∧
    ∀ t ∈ Ioo 0 T, ∀ i, D.sep (Q.x (S/T*t)) (Q.y (S/T*t)) i =
      s*D.sep (P.x t) (P.y t) i := by
  have ht := H.time
  have hb := div_pos G.time ht
  have he := div_mul_cancel₀ S ht.ne'
  obtain ⟨a,ha,hl⟩ := scale_exists hb
  have hh := G.reframe R.symm ha hb he hl
  have hu := Z.reframe R.symm ha hb he
  have hx : (Q.reframe R.symm a (S/T)).x T = (a*s) • P.x T := by
    simp only [Path.reframe,he,m.hx,map_smul,R.symm_apply_apply,smul_smul]
  have hy : (Q.reframe R.symm a (S/T)).y T = (a*s) • P.y T := by
    simp only [Path.reframe,he,m.hy,map_smul,R.symm_apply_apply,smul_smul]
  obtain ⟨hs,hlock⟩ := H.common_clock hh U hu (mul_pos ha m.pos) hx hy
  have heq : s = a⁻¹ := eq_inv_of_mul_eq_one_right hs
  constructor
  · rw [heq]
    field_simp at hl ⊢
    linarith
  · intro t ht' i
    have hh' := (hlock t ht').lengths i
    simp only [Path.reframe,D.sep_scale R.symm ha] at hh'
    rw [← hh',heq,inv_mul_cancel_left₀ ha.ne']

end ThreeBody
