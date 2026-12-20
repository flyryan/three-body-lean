module

public import EqualStep.Vector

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

/-- An offset and an acceleration series with its first two integrals. -/
structure Table (m : ι→ℝ) (o : ι) (ν : ℝ) (J : ι→ι→ps)
    (U B : ι→ℝ) (P : ι→ps) : Prop where
  start : ∀ i, cf 0 (P i)=U i
  offset : ∀ i, cf 1 (P i)=B i
  impulse : ∀ i n, 0 < n →
    cf (n+1) (P i)*((n:ℝ)+1)*n + ν * ((n:ℝ)-1)*n * cf n (P i) =
      2*ν*cf n (P i) + cf n (pull m J P i-pull m J P o)

include hc
lemma Central.integrated (a : Records (reading ν c q o) A)
    (r : Records (power ν c m q o) E) (i : ι) (k : Idx) :
    A i k=pair (rel u o i k) (arrival ν c u b o i k) (E i k) := by
  apply (hc.shift o i k c).law (r i k)
  simpa only [reading_eq] using a i k

lemma Central.initial (a : Records (reading ν c q o) A)
    (r : Records (power ν c m q o) E) (i : ι) (x : V ℝ) :
    cf 0 (project A x i) = Strait.axis u o x i ∧
    cf 1 (project A x i) = Strait.axis b o x i + (2*ν+c)*Strait.axis u o x i := by
  simp only [project_coeff,hc.integrated a r,pair_zero,pair_one,arrival,Strait.axis]
  have g : (fun k => rel b o i k+(2*ν+c)*rel u o i k)=
      (b i-b o)+(2*ν+c) • (u i-u o) := rfl
  rw [g,add_dotProduct,smul_dotProduct,smul_eq_mul]
  exact ⟨rfl,rfl⟩

lemma Central.gain (a : Records (reading ν c q o) A)
    (r : Records (power ν c m q o) E) (i : ι) (x : V ℝ) (l : 0 < n) :
    cf n (project E x i) = cf (n+1) (project A x i)*((n:ℝ)+1)*n := by
  simp only [project_coeff,dotProduct,Finset.sum_mul,hc.integrated a r]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_right_comm _ (x k),mul_right_comm _ (x k),pair_succ l]

lemma Central.step (a : Records (reading ν c q o) A)
    (d : Radii (reading ν c q o) J) (r : Records (power ν c m q o) E)
    (x : V ℝ) (i : ι) (l : 0 < n) :
    cf (n+1) (project A x i)*((n:ℝ)+1)*n + ν * ((n:ℝ)-1)*n * cf n (project A x i) =
      2*ν*cf n (project A x i) + cf n (pull m J (project A x) i-pull m J (project A x) o) := by
  have e := congrArg (cf n) (a.law d r hc.pos i x)
  obtain _|j := n
  · omega
  rw [add_mul,one_mul,map_add,mul_assoc,PowerSeries.coeff_C_mul,mul_comm px,
    PowerSeries.coeff_succ_mul_X,map_add,PowerSeries.coeff_C_mul,hc.gain a r i x l] at e
  rw [←e]
  cases j with
  | zero =>
    have p : cf 0 (project E x i)=0 := by
      simp only [project_coeff,dotProduct]
      exact Finset.sum_eq_zero (fun k _ => by
        rw [(r i k 0).first (hc.thrust_track o c (hc.all o c 0) i k).lim,zero_mul])
    simp [p]
  | succ j =>
    rw [hc.gain a r i x (Nat.succ_pos j)]
    push_cast;ring

end EqualStep
