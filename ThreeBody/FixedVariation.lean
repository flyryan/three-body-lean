module

public import ThreeBody.FixedMinimum

/-! # Euler–Lagrange equation for the fixed-duration minimizer -/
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
variable {p q : E} {δ K L : ℝ} {x y u v w z : ℝ → E} {A B : ℝ → ℝ}

def accel (D : Euler ι) (δ k : ℝ) (a b : E) :=
  (D.field δ k ((a,b),(0,0))).2

lemma accel_cont (D : Euler ι) {X : Type*} [TopologicalSpace X] {a b : X → E}
    (hδ : 0 < δ) (k : ℝ) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun t => accel D δ k (a t) (b t)) := by
  have h : Continuous (fun t => ((a t,b t),((0:E),(0:E)))) :=
    (ha.prodMk hb).prodMk continuous_const
  have hh := ((D.field_continuous (k := k) hδ).comp h).snd
  simpa only [Function.comp_def,accel] using hh

lemma vary_potential (D : Euler ι) (hδ : 0 < δ) (k : ℝ)
    (hx : Continuous x) (hy : Continuous y) (hu : Continuous u) (hv : Continuous v) :
    HasDerivAt (fun r => k*potential D δ (mix r x u) (mix r y v))
      (-work (fun t => (accel D δ k (x t) (y t)).1) x u -
        work (fun t => (accel D δ k (x t) (y t)).2) y v) 0 := by
  let F (s t : ℝ) := k * D.soft δ (mix s x u t) (mix s y v t)
  let A (s t : ℝ) := accel D δ k (mix s x u t) (mix s y v t)
  let G (s t : ℝ) := ⟪(A s t).1,u t-x t⟫ + ⟪(A s t).2,v t-y t⟫
  have hc : Continuous F.uncurry :=
    continuous_const.mul (D.soft_comp hδ (mix_cont hx hu) (mix_cont hy hv))
  have ha : Continuous A.uncurry := accel_cont D hδ k (mix_cont hx hu) (mix_cont hy hv)
  have hg : Continuous G.uncurry :=
    (ha.fst.inner ((hu.sub hx).comp continuous_snd)).add
      (ha.snd.inner ((hv.sub hy).comp continuous_snd))
  have hd (s t : ℝ) : HasDerivAt (fun r => F r t) (G s t) s :=
    D.soft_deriv (k := k) (D.positive_dist hδ _ _)
      (mix_deriv x u t s) (mix_deriv y v t s)
  have hh := differentiate_average hc hg hd
  have h1 : (fun r => ∫ t in (0:ℝ)..1, F r t) =
      (fun r => k*potential D δ (mix r x u) (mix r y v)) := by
    ext
    rw [potential,← intervalIntegral.integral_const_mul]
  rw [h1] at hh
  convert! hh using 1
  have ha0 := accel_cont D hδ k hx hy
  have a1 : Continuous (fun t => ⟪(accel D δ k (x t) (y t)).1,x t-u t⟫) := ha0.fst.inner (hx.sub hu)
  have a2 : Continuous (fun t => ⟪(accel D δ k (x t) (y t)).2,y t-v t⟫) := ha0.snd.inner (hy.sub hv)
  have i1 := a1.intervalIntegrable (μ := volume) 0 1
  have i2 := a2.intervalIntegrable (μ := volume) 0 1
  rw [work,work,sub_eq_add_neg,← neg_add,← intervalIntegral.integral_add i1 i2,← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [G,A,mix,sub_zero,one_smul,zero_smul,add_zero,inner_sub_right]
  ring

structure Fit (D : Euler ι) (p q : E) (δ : ℝ) (P : Path E) (A B : ℝ → ℝ) : Prop where
  first : Test p P.x P.v (fun t => (accel D δ 1 (P.x t) (P.y t)).1) A
  second : Test q P.y P.w (fun t => (accel D δ 1 (P.x t) (P.y t)).2) B

namespace Best
variable (H : Best D p q δ K L x y)
include H

lemma direction (hδ : 0 < δ)
    (X : Test p u v (fun t => (accel D δ 1 (x t) (y t)).1) A)
    (Y : Test q w z (fun t => (accel D δ 1 (x t) (y t)).2) B) :
    0 ≤ A 1+B 1-K-L +
      (-work (fun t => (accel D δ 1 (x t) (y t)).1) x u -
       work (fun t => (accel D δ 1 (x t) (y t)).2) y w) := by
  let a := A 1+B 1-K-L
  have hk : HasDerivAt (fun r => K+L+r*a) a (0:ℝ) :=
    by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const a).const_add (K+L)
  apply minimum_right (hk.add (vary_potential D hδ 1 H.xc H.yc X.xc Y.xc))
  intro r hr
  have h1 := H.px.mix X.kinetic hr
  have h2 := H.py.mix Y.kinetic hr
  have he := H.least _ _ _ _ h1 h2
  have h0 (f g : ℝ → E) : mix 0 f g = f := by ext; simp [mix]
  simp only [Pi.add_apply,h0,zero_mul,add_zero,one_mul,a]
  linarith only [he]

lemma match_tests (hδ : 0 < δ)
    (X : Test p u v (fun t => (accel D δ 1 (x t) (y t)).1) A)
    (Y : Test q w z (fun t => (accel D δ 1 (x t) (y t)).2) B) :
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
    ∃ v w A B, Fit D p q δ ⟨x,y,v,w⟩ A B ∧ A 1 = K ∧ B 1 = L := by
  have hc := accel_cont D hδ 1 H.xc H.yc
  obtain ⟨u,v,A,X⟩ := forced_test p hc.fst
  obtain ⟨w,z,B,Y⟩ := forced_test q hc.snd
  obtain ⟨ex,ey,ha,hb⟩ := H.match_tests hδ X Y
  exact ⟨v,z,A,B,⟨X.replace H.xc ex,Y.replace H.yc ey⟩,ha,hb⟩

end Best

namespace Fit
variable {P : Path E} (H : Fit D p q δ P A B)
include H

lemma dynamics (hδ : 0 < δ) (t : ℝ) (ht : t ∈ inside) :
    Dynamics D δ 1 P t :=
  ⟨D.positive_dist hδ _ _,H.first.dx t ht,H.second.dx t ht,H.first.dv t ht,H.second.dv t ht⟩

end Fit
end Variational.Fixed

end ThreeBody
