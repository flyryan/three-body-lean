module

public import Lath.Distinct

@[expose] public section
noncomputable section
namespace Lath
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle
open Beam Finset Ridge Wake Sail Loom Shadow
open scoped Matrix Classical
open Pier
variable {m X Y Z T W : Label→ℝ} {i j : Label} {P : Label→Label→ℝ}
  {L : Grid Label}
variable {u b : Row Label ℝ} {x y z : V ℝ} {k a : ℝ} {g : Profile}
variable {q v : ℝ → Row Label ℝ} {I : Set ℝ}
variable {τ : Equiv.Perm Label} {o : Bool} {r s : ℝ}
local notation "A₁" => (site m u x)
local notation "B₁" => (site m u y)
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))

def proj (m T : Label→ℝ) (x : V ℝ) (q : Row Label ℝ) := coeff m T (angle q x)

def trace (m X Y Z : Label→ℝ) (x : V ℝ) (q : ℝ→Row Label ℝ) : Block :=
  ⟨fun t=>proj m X x (q t), fun t=>proj m Y x (q t), fun t=>proj m Z x (q t)⟩

lemma read_change {t : ℝ} (h : HasDerivAt q u t) (m T : Label→ℝ) (x : V ℝ) :
    HasDerivAt (fun t=>proj m T x (q t)) (proj m T x u) t := by
  have d i := (Four.dot_deriv (hasDerivAt_pi.mp h i) x).const_mul (m i*T i)
  exact (HasDerivAt.fun_sum (u:=univ) (fun i _ => d i)).div_const _

lemma read_tend (h : Tendsto q atTop (𝓝 u)) (m T : Label→ℝ) (x : V ℝ) :
    Tendsto (fun t=>proj m T x (q t)) atTop (𝓝 (proj m T x u)) := by
  have d i := (limit_dot (tendsto_pi_nhds.mp h i) x).const_mul (m i*T i)
  exact (tendsto_finsetSum univ (fun i _=>d i)).div_const _

lemma read_limit (l : Gives m q u b) (r : proj m T x u=0)
    (j : proj m T x (force m u)=0) :
    Tendsto (fun t=>proj m T x (q t)) atTop (𝓝 (proj m T x b)) := by
  refine (read_tend l.tend m T x).congr' (Eventually.of_forall fun t=>?_ )
  rw [show proj m T x (corrected m q u t)=
    proj m T x (q t) - t*proj m T x u + Real.log t * proj m T x (force m u) from ?_,
    r,j,mul_zero,mul_zero,sub_zero,add_zero]
  simp only [proj,coeff,link,angle,corrected,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    add_dotProduct,sub_dotProduct,smul_dotProduct,smul_eq_mul,mul_div_assoc',
    ←sub_div,←add_div,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intros
  ring

end Lath
