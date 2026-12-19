module

public import Ridge.Turn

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

def tall (m : ι→ℝ) (u : Row ι ℝ) (y : V ℝ) :=
  level m (angle u y)

def offset (m : ι→ℝ) (u : Row ι ℝ) (x : V ℝ) (k : ℝ) :=
  layer (angle (force m u) x) (angle u x) k

namespace Oriented
variable (p : Oriented m u b x y z k)
include p

lemma normal (i : ι) : force m u i ⬝ᵥ z=0 := by
  simp only [force,sum_dotProduct,smul_dotProduct,p.plane,smul_zero,Finset.sum_const_zero]

lemma coordinate (h : Apart u) (i j : ι) :
    let A := angle u x
    let B := tall m u y
    let C := offset m u x k
    let w := len (u j-u i)^2
    w=(A j-A i)^2+(B j-B i)^2 ∧
    spine k (tag m u i j)*w=(A j-A i)*(C j-C i) ∧
    width k (tag m u i j)*w=(C j-C i)^2 := by
  dsimp only [tall,offset,layer]
  rw [diff,len_sq]
  rcases eq_or_ne j i with t|t
  · subst j; simp
  have v : (force m u j-force m u i) ⬝ᵥ z=0 := by rw [sub_dotProduct,p.normal,p.normal,sub_self]
  have A := p.rate j i
  simp only [angle,zero_mul,zero_add,←sub_dotProduct] at A
  have d := dot_pos (sub_ne_zero.mpr (h j i t))
  simp only [spine,width,tag,profile,angle,neg_div,neg_neg]
  refine ⟨by rw [split_dot p.axes (g:=u j-u i) (p.plane j i),sub_dotProduct,sub_dotProduct,sq,sq],?_,?_⟩
  · rw [sub_mul,div_mul_cancel₀ _ d.ne',split_dot p.axes (g:=u j-u i) v,
      split_dot p.axes (g:=u j-u i) (p.plane j i),A]
    simp only [sub_dotProduct]
    ring
  rw [add_mul,add_mul,div_mul_cancel₀ _ d.ne',mul_assoc,neg_mul,div_mul_cancel₀ _ d.ne',
    split_dot p.axes (g:=force m u j-force m u i) v,split_dot p.axes (g:=u j-u i) v, split_dot p.axes (g:=u j-u i) (p.plane j i),A]
  simp only [sub_dotProduct]
  ring
end Oriented

end Ridge
