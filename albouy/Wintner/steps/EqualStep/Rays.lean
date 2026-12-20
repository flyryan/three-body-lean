module

public import EqualStep.Formation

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
variable [Fintype ι] (hc : Central m I q v u b ν)

def thrust (ν c : ℝ) (m : ι→ℝ) (q : ℝ→Row ι ℝ) (o i : ι) (k : Idx) (t : ℝ) :=
  (2*ν*reading ν c q o t i k+rel (force m (reading ν c q o t)) o i k)/scale ν t

lemma thrust_eq (a : 0<ν) (e : 0<t) :
    thrust ν c m q o i k t =
      (2*ν*(rescale ν c (diff q o i k) t/t) + (t/scale ν t)^2*
        diff (fun r => force m (q r)) o i k (clock ν c t))/scale ν t := by
  simp only [thrust,rel,Pi.sub_apply,diff,reading_eq,reading_force a e,mul_sub]

include hc

lemma Central.thrust_track (o : ι) (c : ℝ)
    (z : ∀ i k, Regular n (fun t => reading ν c q o t i k)) (i : ι) (k : Idx) :
    Tracked n (thrust ν c m q o i k) 0 := by
  have g := track_force (q:=reading ν c q o) m (n:=n)
    (fun i k => ⟨z i k,hc.tend o i k c⟩) (rel_apart hc.away o)
  have r := (g i k).sub (g o k)
  have f := ((regular_const n (2*ν)).mul (z i k)).add r.regular
  have s := (hc.tend o i k c).const_mul (2*ν) |>.add r.lim
  rw [rel_force] at s
  have t := congrFun (hc.inward o i) k
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at t
  rw [t] at s
  have y : Tendsto (fun t => 2*ν*reading ν c q o t i k+
      rel (force m (reading ν c q o t)) o i k) atTop (𝓝 0) := by
    simpa only [rel,Pi.sub_apply,neg_mul,add_neg_cancel] using s
  refine ⟨?_,?_⟩
  · change Regular n (fun t => (2*ν*reading ν c q o t i k + rel (force m (reading ν c q o t)) o i k)/scale ν t)
    simp only [div_eq_mul_inv]
    exact f.mul (scale_regular.inverse scale_limit one_ne_zero)
  · simpa only [zero_div] using! y.div (scale_limit (ν:=ν)) one_ne_zero

lemma Central.shift (o i : ι) (k : Idx) (c : ℝ) :
    Shift (rescale ν c (diff q o i k)) (tangent ν c (diff q o i k) (diff v o i k))
      (thrust ν c m q o i k) (rel u o i k) (arrival ν c u b o i k) := by
  have e := (clock_limit (c:=c) hc.pos).eventually hc.late
  have d₁ (t) (a : t∈I) : HasDerivAt (diff q o i k) (diff v o i k t) t :=
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hc.run.first t a) i) k).fun_sub
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hc.run.first t a) o) k)
  have d₂ (t) (a : t∈I) : HasDerivAt (diff v o i k)
      (diff (fun r => force m (q r)) o i k t) t :=
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hc.run.second t a) i) k).fun_sub
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hc.run.second t a) o) k)
  have l := hc.position o i k c
  refine ⟨⟨?_,?_,from_offset l,?_⟩,l⟩
  · filter_upwards [e,eventually_gt_atTop 0] with t hi ht
    exact adjusted_pos hc.pos ht (d₁ _ hi)
  · filter_upwards [e,eventually_gt_atTop 0] with t hi ht
    rw [thrust_eq hc.pos ht]
    exact adjusted_vel hc.pos ht (d₁ _ hi) (d₂ _ hi)
  · exact (hc.thrust_track o c (n:=0) (fun j r => regular_zero (hc.tend o j r c)) i k).lim

lemma Central.all (o : ι) (c : ℝ) (n : ℕ) (i : ι) (k : Idx) :
    Regular n (fun t => reading ν c q o t i k) := by
  induction n generalizing i k with
  | zero => exact regular_zero (hc.tend o i k c)
  | succ n ih =>
    simp only [reading_eq]
    exact (hc.shift o i k c).up (hc.thrust_track o c ih i k).regular

end EqualStep
