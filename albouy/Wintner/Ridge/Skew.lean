module

public import Ridge.Chord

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

namespace Oriented
variable (p : Oriented m u b x y z k)
include p

lemma independent :
    ∃ σ : Label → ι,tri (cut σ (angle u x)) (cut σ (tall m u y))
      (cut σ (offset m u x k))≠0 := by
  obtain ⟨σ,w⟩ := p.out
  have d : cut σ (tall m u y) = cut σ (angle u y) :=
    funext fun _ => diff _ _ _ _
  have f : cut σ (offset m u x k)=cut σ (angle (force m u) x)-k • cut σ (angle u x) := by
    funext i
    simp only [Beam.cut,Ridge.offset,layer,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  exact ⟨σ,by rw [d,f,tri_sub₃,tri_mul₃,diag2,mul_zero,sub_zero];exact w⟩

lemma unique (h : Apart u) (i j : ι)
    (a : angle u x i=angle u x j) (e : tall m u y i=tall m u y j) : i=j := by
  have w := (p.coordinate h i j).1
  rw [a,e,sub_self,sub_self] at w
  by_contra n
  have t := pow_pos (len_pos (sub_ne_zero.mpr (h j i (Ne.symm n)))) 2
  linarith

omit p [Fintype ι] in
lemma direction (w : tri (cut σ X) (cut σ Y) (cut σ Z)≠0) :
    ∃ i j,Y i≠Y j ∧ Z i≠Z j := by
  obtain ⟨o,a,c,h⟩ := triangle (show tri (cut σ Y) (cut σ Z) (cut σ X)≠0 by rw [←cycle];exact w)
  by_contra! b
  by_cases g : Y a=Y o
  · by_cases f : Y c=Y o
    · exact h (by rw [area,g,f];ring)
    have i := b c a (by rwa [g])
    exact h (by rw [area,←i,b c o f,g];ring)
  have j := b a o g
  by_cases t : Y c=Y o
  · have k := b a c (by rwa [t])
    exact h (by rw [area,←k,j];ring)
  exact h (by rw [area,j,b c o t];ring)

lemma free (t : ℝ) :
    ∃ i j,angle u x i-angle u x j ≠ t*(offset m u x k i-offset m u x k j) := by
  obtain ⟨σ,h⟩ := p.independent
  by_contra! b
  apply h
  rw [show cut σ (angle u x)=t • cut σ (offset m u x k) from funext fun _=>b _ _,
    tri_mul₁,diag2,mul_zero]

end Oriented

end Ridge
