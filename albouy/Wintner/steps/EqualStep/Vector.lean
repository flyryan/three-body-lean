module

public import EqualStep.Inverse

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

variable {A E : Row ι ps} {J : ι→ι→ps}
omit [Fintype ι] in
lemma project_coeff (A : Row ι ps) (x : V ℝ) (i : ι) (n : ℕ) :
    cf n (project A x i)= (fun k => cf n (A i k)) ⬝ᵥ x := by
  simp only [project,map_sum,PowerSeries.coeff_mul_C,dotProduct]

def pull (m : ι→ℝ) (J : ι→ι→ps) (P : ι→ps) (i : ι) :=
  ∑ j, pc (m j) * J i j * (P j-P i)

lemma Records.force (a : Records q A) (d : Radii q J) (m : ι→ℝ) (i : ι) (x : V ℝ) :
    Series (fun t => Four.force m (q t) i ⬝ᵥ x)
      (pull m J (project A x) i) := by
  simp only [Four.force,sum_dotProduct,smul_dotProduct,smul_eq_mul,pull]
  exact sum_series _ (F:=fun j t => m j * (len (q t j-q t i))⁻¹^3 * ((q t j-q t i) ⬝ᵥ x))
    (U:=fun j => pc (m j)*J i j*(project A x j - project A x i)) fun j _ =>
    ((const _).mul (d i j)).mul (a.side x i j)

def power (ν c : ℝ) (m : ι→ℝ) (q : ℝ→Row ι ℝ) (o : ι) (t : ℝ) : Row ι ℝ :=
  fun i k => thrust ν c m q o i k t

include hc in
lemma Central.second (o : ι) (c : ℝ) : ∃ E, Records (power ν c m q o) E := by
  have e i k := assemble (fun n => (hc.thrust_track o c (hc.all o c n) i k).regular)
  choose D z using e
  exact ⟨D,z⟩

lemma Records.law (a : Records (reading ν c q o) A) (d : Radii (reading ν c q o) J)
    (r : Records (power ν c m q o) E) (g : 0<ν) (i : ι) (x : V ℝ) :
    (1+pc ν*px)*project E x i =
      pc (2*ν)*project A x i+ (pull m J (project A x) i-pull m J (project A x) o) := by
  have l := (scale_series ν).mul (r.dot x i)
  have y := ((const (2*ν)).mul (a.dot x i)).add
    ((a.force d m i x).sub (a.force d m o x))
  refine l.eq (y.congr ?_)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have s := (scale_pos g ht).ne'
  have h : power ν c m q o t i=
      (scale ν t)⁻¹ • ((2*ν) • reading ν c q o t i+
        (Four.force m (reading ν c q o t) i-Four.force m (reading ν c q o t) o)) := by
    funext j
    simp only [power,thrust,rel,Pi.smul_apply,Pi.add_apply,smul_eq_mul,div_eq_inv_mul]
  rw [h,smul_dotProduct,add_dotProduct,sub_dotProduct,smul_dotProduct,smul_eq_mul,
    smul_eq_mul,mul_inv_cancel_left₀ s]

end EqualStep
