module

public import Lane.Answer

@[expose] public section
noncomputable section
namespace Oar
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a a₁ b₁ c d : ℝ} {k : ℝ}

open Sail

open Ridge
variable {g : Profile} {l j' i' o : ι}

/-- A velocity diagram on which the force is affine and the offset normal
picks out a left eigenvector, but its perpendicular is not a left eigenvector.
The normal is scaled to make the vertical velocity equal to the normal offset,
up to translation. We reverse the in-plane rows in the affine force data. -/
structure Mode (m : ι → ℝ) (u b : Row ι ℝ) (L : Grid ι)
    (x y z : V ℝ) (k a c : ℝ) : Prop where
  pitch : Pitch m u L y x z k 0 c a
  tilt : aligned u b y z
  norm : x ⬝ᵥ x=1
  xy : x ⬝ᵥ y=0
  xz : x ⬝ᵥ z=0
  nz : z≠0

namespace Mode
variable (p : Mode m u b L x y z k a c)
include p

lemma plane (i j : ι) : (u i-u j) ⬝ᵥ z=0 := p.pitch.flat i j

lemma axes : coordinates x y z := fun w h=>(p.pitch.axes w h).trans (add_comm _ _)

lemma rate : Comb (angle u x) (angle u y) (angle (force m u) y) 0 k :=
  fun i j => (p.pitch.first i j).trans (add_comm _ _)

lemma base : area L.o L.a L.c (angle u x) (angle u y)≠0 := by
  intro e
  apply p.pitch.base
  unfold area at *
  linear_combination -e

lemma normal (i : ι) : force m u i ⬝ᵥ z=0 := p.pitch.normal _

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

end Mode

end Oar
