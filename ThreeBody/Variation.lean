module

public import ThreeBody.Parameter
public import ThreeBody.Direct

/-! # The minimizer satisfies the second order equation -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Variational
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {p q : E} {δ T K L : ℝ} {x y u v w z g : ℝ → E} {A B : ℝ → ℝ}

lemma Test.replace (H : Test p u v g A) (hx : Continuous x) (he : EqOn x u unit) :
    Test p x v g A := by
  refine ⟨(he left).trans H.start,(he right).trans H.finish,hx,H.vc,H.gc,H.ac,?_,H.dv,H.da,H.zero⟩
  intro t ht
  exact (H.dx _ ht).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) fun _ h => he h)

lemma work_zero (g : ℝ → E) (h : EqOn x u unit) : work g x u = 0 := by
  have he : work g x u = ∫ _ in (0:ℝ)..1, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht; simp [h ht]
  rw [he]; simp

structure Fit (p q : E) (δ T : ℝ) (P : Path E) (A B : ℝ → ℝ) : Prop where
  first : Test p P.x P.v (fun t => (accel δ (T^2) (P.x t) (P.y t)).1) A
  second : Test q P.y P.w (fun t => (accel δ (T^2) (P.x t) (P.y t)).2) B

namespace Best
variable (H : Best p q δ T K L x y)
include H

lemma direction (hδ : 0 < δ)
    (X : Test p u v (fun t => (accel δ (T^2) (x t) (y t)).1) A)
    (Y : Test q w z (fun t => (accel δ (T^2) (x t) (y t)).2) B) :
    0 ≤ A 1+B 1-K-L +
      (-work (fun t => (accel δ (T^2) (x t) (y t)).1) x u -
       work (fun t => (accel δ (T^2) (x t) (y t)).2) y w) := by
  let a := A 1+B 1-K-L
  have hk : HasDerivAt (fun r => K+L+r*a) a (0:ℝ) :=
    by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const a).const_add (K+L)
  apply minimum_right (hk.add (vary_potential hδ (T^2) H.xc H.yc X.xc Y.xc))
  intro r hr
  have h1 := H.px.mix X.kinetic hr
  have h2 := H.py.mix Y.kinetic hr
  have ht := H.time
  have he := mul_le_mul_of_nonneg_left (H.least _ _ _ _ _ ht h1 h2) ht.le
  unfold cost at he
  rw [mul_add T,mul_div_cancel₀ _ ht.ne',mul_add T,mul_div_cancel₀ _ ht.ne'] at he
  have h0 (f g : ℝ → E) : mix 0 f g = f := by ext; simp [mix]
  simp only [Pi.add_apply,h0,zero_mul,add_zero,a]
  linarith only [he]

lemma match_tests (hδ : 0 < δ)
    (X : Test p u v (fun t => (accel δ (T^2) (x t) (y t)).1) A)
    (Y : Test q w z (fun t => (accel δ (T^2) (x t) (y t)).2) B) :
    EqOn x u unit ∧ EqOn y w unit ∧ A 1 = K ∧ B 1 = L := by
  have hd := H.direction hδ X Y
  have he (t : ℝ) (ht : t ∈ unit) : x t = u t ∧ y t = w t := by
    have h1 := H.px.compare _ _ _ _ X t ht
    have h2 := H.py.compare _ _ _ _ Y t ht
    have hs : ‖x t-u t‖^2 + ‖y t-w t‖^2 ≤ 0 := by linarith only [h1,h2,hd]
    have h0 := le_antisymm hs (add_nonneg (sq_nonneg _) (sq_nonneg _))
    obtain ⟨ha,hb⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h0
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ha)),
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hb))⟩
  have ex : EqOn x u unit := fun t ht => (he t ht).1
  have ey : EqOn y w unit := fun t ht => (he t ht).2
  have ha := H.px.compare _ _ _ _ X 1 right
  have hb := H.py.compare _ _ _ _ Y 1 right
  rw [work_zero _ ex,work_zero _ ey] at hd
  rw [work_zero _ ex,ex right,sub_self,norm_zero] at ha
  rw [work_zero _ ey,ey right,sub_self,norm_zero] at hb
  exact ⟨ex,ey,by linarith only [ha,hb,hd],by linarith only [ha,hb,hd]⟩

theorem solve [CompleteSpace E] (hδ : 0 < δ) :
    ∃ v w A B, Fit p q δ T ⟨x,y,v,w⟩ A B ∧ A 1 = K ∧ B 1 = L := by
  have hc := accel_cont hδ (T^2) H.xc H.yc
  obtain ⟨u,v,A,X⟩ := forced_test p hc.fst
  obtain ⟨w,z,B,Y⟩ := forced_test q hc.snd
  obtain ⟨ex,ey,ha,hb⟩ := H.match_tests hδ X Y
  exact ⟨v,z,A,B,⟨X.replace H.xc ex,Y.replace H.yc ey⟩,ha,hb⟩

lemma free_time : K + L = T^2*potential δ x y := by
  have ht := H.time
  have hm : IsLocalMin (fun s => cost δ s K L x y) T := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact H.least _ _ _ _ _ hs H.px H.py
  have hd := ((hasDerivAt_const T (K+L)).div (hasDerivAt_id' T) ht.ne').add
    ((hasDerivAt_id' T).mul_const (potential δ x y))
  have hh := hm.hasDerivAt_eq_zero hd
  field_simp at hh
  linarith only [hh]

end Best

namespace Fit
variable {P : Path E} (H : Fit p q δ T P A B)
include H

lemma dynamics (hδ : 0 < δ) (t : ℝ) (ht : t ∈ inside) :
    Dynamics equal δ (T^2) P t :=
  ⟨equal.positive_dist hδ _ _,H.first.dx t ht,H.second.dx t ht,H.first.dv t ht,H.second.dv t ht⟩

lemma point_energy (hδ : 0 < δ) (h : A 1+B 1=T^2*potential δ P.x P.y)
    (t : ℝ) (ht : t ∈ inside) :
    P.energy2 t = 2*(T^2 * equal.soft δ (P.x t) (P.y t)) := by
  let e := P.energy2 t - 2*(T^2*equal.soft δ (P.x t) (P.y t))
  let f (s : ℝ) := equal.soft δ (P.x s) (P.y s)
  have hf : Continuous f := equal.soft_comp hδ H.first.xc H.second.xc
  let W (s : ℝ) := A s + B s - T^2*primitive f s
  have hc : Continuous W := (H.first.ac.add H.second.ac).sub
    (continuous_const.mul (primitive_cont hf))
  have hd (s : ℝ) (hs : s ∈ inside) : HasDerivAt W (e/2) s := by
    have hh : P.energy2 s - 2*(T^2*f s) = e :=
      const_open (fun u hu => (H.dynamics hδ u hu).energy) hs ht
    convert! ((H.first.da _ hs).add (H.second.da _ hs)).sub
      ((primitive_deriv hf s).const_mul (T^2)) using 1
    unfold Path.energy2 at hh
    linarith only [hh]
  obtain ⟨s,_,he⟩ := exists_hasDerivAt_eq_slope W (fun _ => e/2)
    (zero_lt_one : (0:ℝ) < 1) hc.continuousOn hd
  have h1 : W 1 = 0 := sub_eq_zero.mpr h
  have h0 : W 0 = 0 := by simp [W,H.first.zero,H.second.zero,primitive]
  rw [h1,h0] at he
  exact sub_eq_zero.mp (show e = 0 by linarith only [he])

end Fit
end Variational

end ThreeBody
