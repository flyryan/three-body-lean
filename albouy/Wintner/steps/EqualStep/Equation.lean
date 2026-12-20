module

public import EqualStep.Integrate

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

/-- A second-order equation after the change of independent variable. -/
structure Shift (q v h : ℝ → ℝ) (u c : ℝ) : Prop extends Trend q v h u 0 where
  room : Tendsto (fun t => q t-t*u) atTop (𝓝 c)

def pair (u c : ℝ) (s : ps) := pc u + (prim 0 (prim 1 s)+pc c)*px

theorem Shift.improve (d : Shift q v h u c) (a : Matches n h s) :
    Matches (n+1) (fun t => q t/t) (pair u c s) := by
  have e : Matches n (fun t => t*(v t-u)) (prim 1 s) := by
    simpa only [pow_one] using a.raise (k:=1) (by decide)
      (g:=v) (by simpa only [pow_one] using d.vel) d.toTrend.limit.1
  have e' := e.keep (by simpa using d.toTrend.limit.2) d.room (by
    filter_upwards [d.pos,eventually_gt_atTop 0] with t b ht
    rw [mul_div_cancel_left₀ _ ht.ne']
    simpa using b.fun_sub ((hasDerivAt_id' t).mul_const u))
  apply ((const u (n+1)).add e'.shift).congr
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  field_simp; ring

lemma Shift.up (d : Shift q v h u c) (a : Regular n h) :
    Regular (n+1) (fun t => q t/t) := a.elim fun _ h => ⟨_,d.improve h⟩

lemma Shift.law (d : Shift q v h u c) (a : Series h s)
    (f : Series (fun t => q t/t) p) : p=pair u c s := by
  apply f.eq
  intro n
  exact (d.improve (a n)).down (Nat.le_succ n)

lemma pair_zero : cf 0 (pair u c s)=u := by simp [pair]

lemma pair_one : cf 1 (pair u c s)=c := by
  rw [pair,map_add,PowerSeries.coeff_succ_mul_X]
  simp [prim]

lemma pair_succ (l : 0 < i) : cf (i+1) (pair u c s) * ((i:ℝ)+1)*i=cf i s := by
  rw [pair,map_add,PowerSeries.coeff_succ_mul_X]
  simp [prim,PowerSeries.coeff_C,l.ne']
  field_simp

end EqualStep
