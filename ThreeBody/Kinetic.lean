module

public import ThreeBody.Ejection
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Closed kinetic constraints and a one-corner action certificate -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
open MeasureTheory
namespace Variational
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev unit := Icc (0:ℝ) 1
abbrev inside := Ioo (0:ℝ) 1
lemma left : (0:ℝ) ∈ unit := left_mem_Icc.mpr zero_le_one
lemma right : (1:ℝ) ∈ unit := right_mem_Icc.mpr zero_le_one

/-- A comparison path with its velocity, acceleration and cumulative kinetic cost. -/
structure Test (p : E) (x v g : ℝ → E) (A : ℝ → ℝ) : Prop where
  start : x 0 = 0
  finish : x 1 = p
  xc : Continuous x
  vc : Continuous v
  gc : Continuous g
  ac : Continuous A
  dx : ∀ t ∈ inside, HasDerivAt x (v t) t
  dv : ∀ t ∈ inside, HasDerivAt v (g t) t
  da : ∀ t ∈ inside, HasDerivAt A (‖v t‖^2/2) t
  zero : A 0 = 0

def work (g x y : ℝ → E) := ∫ t in (0:ℝ)..1, ⟪g t,x t-y t⟫

/-- The epigraph only uses positions. Each inequality persists in a uniform limit. -/
structure Kinetic (p : E) (x : ℝ → E) (K : ℝ) : Prop where
  start : x 0 = 0
  finish : x 1 = p
  cont : ContinuousOn x unit
  chord : ∀ a ∈ unit, ∀ b ∈ unit, a ≤ b → ‖x b-x a‖^2 ≤ 2*(b-a)*K
  compare : ∀ y v g A, Test p y v g A → ∀ t ∈ unit,
    A 1 - work g x y + ‖x t-y t‖^2/2 ≤ K

/-- A corner at time c is allowed to make reflection of a prefix admissible. -/
structure Certificate (x : ℝ → E) (A : ℝ → ℝ) (c : ℝ) : Prop where
  xc : ContinuousOn x unit
  ac : ContinuousOn A unit
  deriv : ∀ t ∈ inside, t ≠ c → ∃ v, HasDerivAt x v t ∧ HasDerivAt A (‖v‖^2/2) t

lemma mono_corner {f : ℝ → ℝ} {c : ℝ} (hc : ContinuousOn f unit)
    (h : ∀ t ∈ inside, t ≠ c → ∃ d, HasDerivAt f d t ∧ 0 ≤ d) :
    MonotoneOn f unit := by
  have segment {a b : ℝ} (ha : a ∈ unit) (hb : b ∈ unit) (hab : a ≤ b)
      (hout : c ≤ a ∨ b ≤ c) : f a ≤ f b := by
    have hh (t : ℝ) (ht : t ∈ Ioo a b) :
        HasDerivAt f (deriv f t) t ∧ 0 ≤ deriv f t := by
      have ht' : t ∈ inside := ⟨ha.1.trans_lt ht.1,ht.2.trans_le hb.2⟩
      obtain ⟨d,hd,hp⟩ := h t ht' (by rcases hout with h|h <;> linarith [ht.1,ht.2])
      rw [hd.deriv]
      exact ⟨hd,hp⟩
    exact mono_closed (hc.mono (Icc_subset_Icc ha.1 hb.2)) (fun _ ht => (hh _ ht).1)
      (fun _ ht => (hh _ ht).2) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  intro a ha b hb hab
  by_cases he : c ≤ a ∨ b ≤ c
  · exact segment ha hb hab he
  push Not at he
  have hci : c ∈ unit := ⟨ha.1.trans he.1.le,he.2.le.trans hb.2⟩
  exact (segment ha hci he.1.le (Or.inr le_rfl)).trans (segment hci hb he.2.le (Or.inl le_rfl))

namespace Certificate
variable {x y v g : ℝ → E} {A B : ℝ → ℝ} {c a b : ℝ} {p : E}
variable (H : Certificate x A c)
include H

lemma mono : MonotoneOn A unit := by
  apply mono_corner (c := c) H.ac
  intro t ht he
  obtain ⟨u,_,hu⟩ := H.deriv t ht he
  exact ⟨_,hu,by positivity⟩

lemma chord (ha : a ∈ unit) (hb : b ∈ unit) (hab : a ≤ b) :
    ‖x b-x a‖^2 ≤ 2*(b-a)*(A b-A a) := by
  rcases hab.eq_or_lt with h|h
  · subst b; simp
  let w := x b-x a
  let r := b-a
  let f (t : ℝ) := 2*r^2*A t + ‖w‖^2*t - 2*r*⟪w,x t⟫
  have hc : ContinuousOn f unit :=
    ((continuousOn_const.mul H.ac).add (continuousOn_const.mul continuousOn_id)).sub
      (continuousOn_const.mul (continuousOn_const.inner H.xc))
  have hm : MonotoneOn f unit := by
    apply mono_corner (c := c) hc
    intro t ht he
    obtain ⟨u,hu,hd⟩ := H.deriv t ht he
    refine ⟨‖w - r • u‖^2,?_,sq_nonneg _⟩
    convert! ((hd.const_mul (2*r^2)).add ((hasDerivAt_id' t).const_mul (‖w‖^2))).sub
      (((hasDerivAt_const t w).inner ℝ hu).const_mul (2*r)) using 1
    simp only [norm_sub_sq_real,inner_zero_left,real_inner_smul_right,norm_smul,
      Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  have hw : ⟪w,x b⟫ - ⟪w,x a⟫ = ‖w‖^2 := by
    rw [← inner_sub_right]; exact real_inner_self_eq_norm_sq _
  have hh := hm ha hb hab
  unfold f r at hh
  change ‖w‖^2 ≤ _
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  linarith only [hh,congrArg (fun t => (b-a)*t) hw]

lemma comparison (hx : x 0 = 0) (hy : x 1 = p) (h0 : A 0 = 0)
    (Y : Test p y v g B) {t : ℝ} (ht : t ∈ unit) :
    B 1 - work g x y + ‖x t-y t‖^2/2 ≤ A 1 := by
  let F (s : ℝ) := ⟪g s,x s-y s⟫
  let W (s : ℝ) := ∫ u in (0:ℝ)..s, F u
  let C (s : ℝ) := A s - B s - ⟪v s,x s-y s⟫ + W s
  have hd := H.xc.sub Y.xc.continuousOn
  have hF : ContinuousOn F unit := Y.gc.continuousOn.inner hd
  have hW : ContinuousOn W unit := by
    have hf : IntegrableOn F (uIcc 0 1) volume := by
      rw [uIcc_of_le zero_le_one]
      exact hF.integrableOn_Icc
    simpa only [uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval hf
  have hC : Certificate (fun s => x s - y s) C c := by
    refine ⟨hd,((H.ac.sub Y.ac.continuousOn).sub (Y.vc.continuousOn.inner hd)).add hW,?_⟩
    intro s hs he
    obtain ⟨u,hu,hA⟩ := H.deriv s hs he
    have hxy := hu.sub (Y.dx s hs)
    refine ⟨u-v s,hxy,?_⟩
    have hi : uIcc 0 s ⊆ unit := by
      rw [uIcc_of_le hs.1.le]
      exact Icc_subset_Icc_right hs.2.le
    have hf : HasDerivAt W (F s) s :=
      intervalIntegral.integral_hasDerivAt_right (hF.mono hi).intervalIntegrable
        ((hF.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
        (hF.continuousAt (Icc_mem_nhds hs.1 hs.2))
    convert! (((hA.sub (Y.da s hs)).sub ((Y.dv s hs).inner ℝ hxy)).add hf) using 1
    simp only [norm_sub_sq_real,Pi.sub_apply,F,inner_sub_right,real_inner_self_eq_norm_sq,
      real_inner_comm (v s) u]
    ring
  have hcz : C 0 = 0 := by simp [C,W,h0,Y.zero,hx,Y.start]
  have hco : C 1 = A 1 - B 1 + work g x y := by
    simp only [C,W,F,hy,Y.finish,sub_self,inner_zero_right,sub_zero,work]
  have h1 := hC.chord left ht ht.1
  have h2 := hC.mono ht right ht.2
  have h3 := hC.mono left ht ht.1
  rw [hx,Y.start,hcz,sub_zero,sub_zero,sub_zero,sub_zero] at h1
  linarith only [h1,h2,h3,hcz,hco,mul_le_mul_of_nonneg_right ht.2
    (show 0 ≤ C t by linarith only [h3,hcz])]

lemma kinetic (hx : x 0 = 0) (hy : x 1 = p) (h0 : A 0 = 0) : Kinetic p x (A 1) := by
  refine ⟨hx,hy,H.xc,?_,fun _ _ _ _ Y _ ht => H.comparison hx hy h0 Y ht⟩
  intro a ha b hb hab
  refine (H.chord ha hb hab).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  have hl := H.mono left ha ha.1
  rw [h0] at hl
  exact (sub_le_self _ hl).trans (H.mono hb right hb.2)

end Certificate
end Variational

end ThreeBody
