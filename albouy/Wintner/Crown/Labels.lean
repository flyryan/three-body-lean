module

public import Crown.All

@[expose] public section
noncomputable section
namespace Crown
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

open Ridge
open scoped Classical
variable {a' j' : ι}
local notation "U" => angle u x
local notation "T" => tall m u y
local notation "Z'" => offset m u x k
local notation "list" => Hit (angle u x) (tall m u y) (offset m u x k)
variable (p : Oriented m u b x y z k)

lemma factor {d e z a b w : ℝ} (l : w^2 = d^2+e^2) (n : a*w^2=d*z)
    (g : b*w^2=z^2) (x : d=r*z) (y : |z|=s*|e|) (q : e≠0) :
    a=r*b ∧ b*(r^2*s^2+1)=s^2 := by
  have t : w^2≠0 := by
    rw [l];exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero q)).ne'
  have c : z^2=s^2*e^2 := by
    rw [←sq_abs z,y,mul_pow,sq_abs]
  refine ⟨mul_right_cancel₀ t ?_,mul_right_cancel₀ (pow_ne_zero 2 q) ?_⟩
  · rw [n,x,mul_assoc,mul_assoc r b,g,sq]
  rw [x,mul_pow,c] at l
  rw [l,c] at g
  linear_combination g

include p in
lemma freq (h : Apart u) (w : list r s i j) :
    spine k (tag m u i j)=r*width k (tag m u i j) ∧
    width k (tag m u i j)*(r^2*s^2+1)=s^2 := by
  obtain ⟨a,d,l⟩ := p.coordinate h i j
  exact factor a d l w.flip.line w.flip.rate (sub_ne_zero.mpr w.flip.height)

include p in
lemma correspond (h : Apart u) (w : list r s i j) :
    Sail.oneBin m u (tag m u i j) a' j' ↔ list r s a' j' := by
  refine ⟨fun q=>p.transfer h w q,fun q=>?_⟩
  obtain ⟨d,l⟩ := freq p h w
  obtain ⟨e,t⟩ := freq p h q
  have g : width k (tag m u a' j')=width k (tag m u i j) :=
    mul_right_cancel₀ (by positivity) (t.trans l.symm)
  rw [g] at e
  have f := e.trans d.symm
  unfold spine at f
  unfold width at g
  have h₁ : (tag m u a' j').1=(tag m u i j).1 := by linarith
  rw [h₁] at g
  exact Prod.ext h₁ (by linarith)

end Crown
