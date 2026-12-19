module

public import Lath.Split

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

variable (p : Wake.Deck m u b L x y z k a)
include p

lemma coplanar {Q:Row Label ℝ} {n:V ℝ} (h : ∀ i j,(Q i-Q j) ⬝ᵥ n=0)
    (e : ∑ i,m i*T i=0) :
    proj m T x Q * (n ⬝ᵥ x) + proj m T y Q * (n ⬝ᵥ y) +
      proj m T z Q * ((n ⬝ᵥ z)/(z ⬝ᵥ z))=0 := by
  have j : proj m T n Q=0 := by
    have r : Comb T T (angle Q n) 0 0 := by
      intro i j
      rw [zero_mul,add_zero]
      exact (sub_dotProduct _ _ _).symm.trans (h i j)
    rw [proj,coeff,Loom.expand r m T e 0,zero_mul,add_zero,zero_div]
  rw [←j]
  conv_rhs => rw [space p n]
  simp only [proj,coeff,link,angle,dotProduct_add,dotProduct_smul,smul_eq_mul,
    div_mul_eq_mul_div,←add_div,sum_mul,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intros
  ring

omit p in
lemma minor (A B C D E F G H I U V W : ℝ) (r : U≠0 ∨ V≠0 ∨ W≠0)
    (h : A*U+B*V+C*W=0) (i : D*U+E*V+F*W=0) (j : G*U+H*V+I*W=0) :
    A*(E*I-H*F)-D*(B*I-H*C)+G*(B*F-E*C)=0 := by
  rcases r with r|r|r
  · apply mul_left_cancel₀ r
    linear_combination (E*I-H*F)*h-(B*I-H*C)*i+(B*F-E*C)*j
  · apply mul_left_cancel₀ r
    linear_combination (F*G-D*I)*h+(A*I-C*G)*i+(C*D-F*A)*j
  apply mul_left_cancel₀ r
  linear_combination (D*H-G*E)*h+(G*B-A*H)*i+(A*E-D*B)*j

lemma somewhere (n : V ℝ) (h : n≠0) :
    n ⬝ᵥ x ≠ 0 ∨ n ⬝ᵥ y ≠ 0 ∨ (n ⬝ᵥ z)/(z ⬝ᵥ z) ≠0 := by
  by_contra! e
  have v := space p n
  exact h (by simpa only [e.1,e.2.1,e.2.2,zero_smul,zero_add] using v)

end Lath
