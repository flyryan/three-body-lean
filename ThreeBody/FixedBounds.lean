module

public import ThreeBody.FixedMirror
public import ThreeBody.FlightInitial

/-! # A kinetic bound uniform in the regularization parameter -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
open MeasureTheory
namespace Variational.Fixed
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {p q : E} {δ : ℝ} {P : Path E} {A B : ℝ → ℝ}

lemma softened_below (hδ : 0 ≤ δ) (h : D.Regular p q) : D.soft δ p q ≤ D.V p q := by
  apply Finset.sum_le_sum
  intro i _
  have hs : D.sep p q i ≤ Real.sqrt (D.distSq δ p q i) := by
    have he : Real.sqrt (D.sep p q i ^2) = D.sep p q i :=
      Real.sqrt_sq (norm_nonneg _)
    exact he.symm.le.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_left hδ))
  exact div_le_div_of_nonneg_left (D.pos i).le (h i) hs

lemma force_below {t : ℝ} (H : Dynamics D δ 1 P t) (hδ : 0 ≤ δ) :
    (D.matrix δ 1 (P.x t) (P.y t)).Q (P.x t) (P.y t) ≤ D.soft δ (P.x t) (P.y t) := by
  rw [Euler.matrix_eq,Euler.soft]
  apply Finset.sum_le_sum
  intro i _
  have hd := H.safe i
  have hr := Real.sqrt_pos.mpr hd
  have hc := D.pos i
  unfold Euler.weight
  field_simp
  rw [Real.sq_sqrt hd.le,Euler.distSq]
  exact le_add_of_nonneg_left hδ

namespace Fit
variable (F : Fit D p q δ P A B)
include F

lemma radial_c : Continuous P.radial :=
  (F.first.xc.inner F.first.vc).add (F.second.xc.inner F.second.vc)

lemma conserved (hδ : 0 < δ) {t : ℝ} (ht : t ∈ inside) :
    P.energy2 t-2*D.soft δ (P.x t) (P.y t) =
    P.energy2 1-2*D.soft δ (P.x 1) (P.y 1) := by
  let f (s : ℝ) := P.energy2 s-2*D.soft δ (P.x s) (P.y s)
  have hc : Continuous f := ((F.first.vc.norm.pow 2).add (F.second.vc.norm.pow 2)).sub
    (continuous_const.mul (D.soft_comp hδ F.first.xc F.second.xc))
  have hd (s : ℝ) (hs : s ∈ inside) : HasDerivAt f 0 s := by
    simpa only [one_mul,f] using (F.dynamics hδ s hs).energy
  exact end_eq zero_lt_one (f := fun _ => f t) (g := f) continuousOn_const hc.continuousOn
    (fun _ h => const_open hd ht h)

lemma balance_bound (hδ : 0 < δ) :
    A 1+B 1 ≤ P.radial 1-(P.energy2 1/2-D.soft δ (P.x 1) (P.y 1)) := by
  let e := P.energy2 1/2-D.soft δ (P.x 1) (P.y 1)
  let f (t : ℝ) := P.radial t-A t-B t-e*t
  have hc : Continuous f := ((F.radial_c.sub F.first.ac).sub F.second.ac).sub
    (continuous_const.mul continuous_id)
  let g (t : ℝ) := Dynamics.rate D δ 1 P t-‖P.v t‖^2/2-‖P.w t‖^2/2-e
  have hd (t : ℝ) (ht : t ∈ inside) : HasDerivAt f (g t) t := by
    simpa only [mul_one] using! ((((F.dynamics hδ t ht).radial.sub (F.first.da _ ht)).sub
      (F.second.da _ ht)).sub ((hasDerivAt_id' t).const_mul e))
  have hg (t : ℝ) (ht : t ∈ inside) : 0 ≤ g t := by
    have he := F.conserved hδ ht
    unfold g Dynamics.rate e Path.energy2
    unfold Path.energy2 at he
    linarith only [he,force_below (F.dynamics hδ t ht) hδ.le]
  have hh := mono_closed hc.continuousOn hd hg left right zero_le_one
  have h0 : P.radial 0 = 0 := by simp [Path.radial,F.first.start,F.second.start]
  simp only [f,F.first.zero,F.second.zero,h0,mul_zero,sub_zero,mul_one] at hh
  unfold e at hh
  linarith only [hh]

lemma radial_cap (H : Fan D δ 1 1 P) : P.radial 1 ≤ P.I 1 := by
  have hc : Continuous P.I := (F.first.xc.norm.pow 2).add (F.second.xc.norm.pow 2)
  have h : Continuous (fun t => P.radial t*t) := F.radial_c.mul continuous_id
  rw [← mul_one (P.radial 1)]
  apply le_of_tendsto_of_tendsto (end_tendsto zero_lt_one h.continuousOn)
    (end_tendsto zero_lt_one hc.continuousOn)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  have hu := H.upper ht (P.x t) (P.y t)
  rw [Form.eval_inner,← (H.rep ht).1,← (H.rep ht).2] at hu
  exact (le_div_iff₀ ht.1).mp hu

lemma kinetic_cap (hδ : 0 < δ) (hp : independent p q) (H : Fan D δ 1 1 P) :
    A 1+B 1 ≤ ‖p‖^2+‖q‖^2+D.V p q := by
  have hreg : D.Regular (P.x 1) (P.y 1) := by
    apply regular_rank (P := P) (t := 1)
    rw [Path.detGram,F.first.finish,F.second.finish]
    exact hp
  have hh : 0 ≤ P.energy2 1 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hl : A 1+B 1 ≤ P.I 1+D.V (P.x 1) (P.y 1) := by
    linarith only [hh,F.radial_cap H,F.balance_bound hδ,softened_below hδ.le hreg]
  simpa only [Path.I,F.first.finish,F.second.finish] using hl

end Fit

lemma soft_bounded [ProperSpace E] (D : Euler ι) (hp : independent p q)
    (hδ : 0 < δ) : ∃ P : Path E, Fan D δ 1 1 P ∧
    BoundedArc (2*(‖p‖^2+‖q‖^2+D.V p q)) P ∧ P.x 1 = p ∧ P.y 1 = q := by
  obtain ⟨K,L,x,y,H⟩ := exists_best D p q hδ hp.size
  obtain ⟨v,w,A,B,F,ha,hb⟩ := H.solve hδ
  subst K L
  have hf := F.fan H hδ hp
  have hk := F.kinetic_cap hδ hp hf
  refine ⟨_,hf,⟨H.px.start,H.py.start,H.px.cont,H.py.cont,?_,?_⟩,H.px.finish,H.py.finish⟩
  · intro a ha b hb hab
    apply (H.px.chord a ha b hb hab).trans
    have he := (le_add_of_nonneg_right H.py.nonneg).trans hk
    linarith only [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hab)]
  intro a ha b hb hab
  apply (H.py.chord a ha b hb hab).trans
  have he := (le_add_of_nonneg_left H.px.nonneg).trans hk
  linarith only [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hab)]

end Variational.Fixed

end ThreeBody
