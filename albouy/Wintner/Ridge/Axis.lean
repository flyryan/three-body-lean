module

public import Ridge.Newton

@[expose] public section
noncomputable section
namespace Ridge
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle interaction
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c d : ℝ} {k : ℝ}

open Sail

variable {τ : Equiv.Perm ι}

omit [Fintype ι] in
lemma pivot {a c : ι} (y : Linked τ x false u)
    (i : τ a=a) (j : τ c=c) (h : u a≠u c) (n : (u a-u c) ⬝ᵥ z=0) :
    x ⬝ᵥ z=0 := by
  have r := y a c
  rw [i,j] at r
  let d := 2*((u a-u c) ⬝ᵥ x)/(x ⬝ᵥ x)
  change u a-u c= -((u a-u c)-d • x) at r
  have nz : d≠0 := by
    intro e
    rw [e,zero_smul,sub_zero] at r
    apply h
    funext k
    have w := congrFun r k
    simp only [Pi.sub_apply,Pi.neg_apply] at w
    linarith
  have p := congrArg (fun t=>t ⬝ᵥ z) r
  simp only [neg_dotProduct,sub_dotProduct,smul_dotProduct,smul_eq_mul] at n p
  have : d * (x ⬝ᵥ z)=0 := by linarith
  exact (mul_eq_zero.mp this).resolve_left nz

lemma through (w : x ⬝ᵥ z=0) (p : ∀ i,0<m i) (h : ∀ i,m (τ i)=m i)
    (l : Linked τ x false u) (a : τ i=i) :
    (u i-Chords.center m u) ⬝ᵥ z=0 := by
  have e (j : ι) : angle u z i-angle u z j= -(angle u z i-angle u z (τ j)) := by
    have r := l i j
    rw [a] at r
    have t := congrArg (fun v=>v ⬝ᵥ z) r
    simpa only [angle,move,mirror,Bool.false_eq_true,ite_false,neg_dotProduct,
      sub_dotProduct,smul_dotProduct,w,smul_zero,sub_zero] using t
  have d := Equiv.sum_comp τ (fun j=>m j*(angle u z i-angle u z j))
  simp only [h] at d
  have f : (∑ j,m j*(angle u z i-angle u z j))=0 := by
    have r : (∑ j,m j*(angle u z i-angle u z j))= -∑ j,m j*(angle u z i-angle u z (τ j)) := by
      rw [←sum_neg_distrib]
      exact sum_congr rfl fun j _ => by rw [e j,mul_neg]
    rw [d] at r
    linarith
  have b : level m (angle u z) i=0 := by rw [weighted p, f,zero_div]
  simpa only [level,angle,Chords.center,sub_dotProduct,sum_dotProduct,smul_dotProduct,
    smul_eq_mul,div_eq_inv_mul] using b

end Ridge
