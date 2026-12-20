module

public import EqualStep.Track
public import Firth.Central

@[expose] public section
noncomputable section
namespace EqualStep
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {f g h q v : ℝ → ℝ} {u w a c d b : ℝ} {n i k : ℕ} {s p r : ps}
variable {ν t : ℝ}

open Tilt Four
variable {ι : Type} {m : ι→ℝ} {o i j : ι} {k : Idx} {x y z : V ℝ}
  {q v : ℝ→Row ι ℝ} {u b : Row ι ℝ} {I : Set ℝ}

def rel {K : Type} [Sub K] (w : Row ι K) (o : ι) : Row ι K := fun i => w i - w o
def diff (q : ℝ→Row ι ℝ) (o i : ι) (k : Idx) (t : ℝ) := rel (q t) o i k

lemma rel_sub {K : Type} [AddCommGroup K] (w : Row ι K) (o i j : ι) :
    rel w o i - rel w o j = w i - w j := sub_sub_sub_cancel_right _ _ _

def reading (ν c : ℝ) (q : ℝ→Row ι ℝ) (o : ι) (t : ℝ) : Row ι ℝ :=
  (scale ν t/t) • rel (q (clock ν c t)) o

lemma reading_eq :
    reading ν c q o t i k=rescale ν c (diff q o i k) t/t := by
  simp only [reading,rescale,diff,Pi.smul_apply,smul_eq_mul]
  ring

lemma rel_apart (a : Four.Apart u) (o : ι) : Four.Apart (rel u o) := by
  intro i j e h
  exact (sub_ne_zero.mpr (a i j e)) ((rel_sub u o i j).symm.trans (sub_eq_zero.mpr h))

variable [Fintype ι]

lemma rel_force (m : ι→ℝ) (u : Row ι ℝ) (o : ι) : force m (rel u o)=force m u := by
  funext i; simp only [force,rel_sub]

lemma reading_force (h : 0<ν) (e : 0<t) :
    force m (reading ν c q o t) i k=(t/scale ν t)^2*force m (q (clock ν c t)) i k := by
  have u (j : ι) : reading ν c q o t j - reading ν c q o t i =
      (scale ν t/t) • (q (clock ν c t) j-q (clock ν c t) i) := by
    simpa only [reading,Pi.smul_apply,rel_sub] using
      (smul_sub (scale ν t/t) (rel (q (clock ν c t)) o j) (rel (q (clock ν c t)) o i)).symm
  have w := scale_pos h e
  simp only [force,Finset.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [u,norm_scale _ (div_pos w e)]
  simp only [Pi.smul_apply,smul_eq_mul,mul_inv_rev,div_eq_mul_inv,inv_inv]
  field_simp

def arrival (ν c : ℝ) (u b : Row ι ℝ) (o i : ι) (k : Idx) :=
  rel b o i k + (2*ν+c)*rel u o i k

structure Central (m : ι → ℝ) (I : Set ℝ) (q v : ℝ → Row ι ℝ)
    (u b : Row ι ℝ) (ν : ℝ) : Prop extends Separate m I q v u where
  pos : 0<ν
  inward : Firth.CenteredLine m u (-(2*ν))
  intercept : Gives m q u b

variable (hc : Central m I q v u b ν)
include hc

lemma Central.position (o i : ι) (k : Idx) (c : ℝ) :
    Tendsto (fun t => rescale ν c (diff q o i k) t-t*rel u o i k) atTop
      (𝓝 (arrival ν c u b o i k)) := by
  apply offset hc.pos
  have e := hc.intercept i k |>.sub (hc.intercept o k)
  have g := congrFun (hc.inward o i) k
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at g
  refine e.congr' (Eventually.of_forall fun t => ?_)
  simp only [diff,rel,Pi.sub_apply]
  rw [show force m u i k = _ from sub_eq_iff_eq_add.mp g]
  ring

lemma Central.tend (o i : ι) (k : Idx) (c : ℝ) :
    Tendsto (fun t => reading ν c q o t i k) atTop (𝓝 (rel u o i k)) := by
  simp only [reading_eq]; exact from_offset (hc.position o i k c)

end EqualStep
