module

public import Sail.Torque

@[expose] public section
noncomputable section
namespace Sail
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
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c d : ℝ}

/-- Two orthonormal axes in a plane. No convention on the length of the normal is needed. -/
def coordinates (x y z : V ℝ) := ∀ h : V ℝ,h ⬝ᵥ z=0 → h=(h ⬝ᵥ y) • y+(h ⬝ᵥ x) • x

/-- A velocity plane with two projected rows on which gravity is affine.
The second row is not an eigenvector. -/
structure Pitch (m : ι → ℝ) (u : Row ι ℝ) (L : Grid ι)
    (x y z : V ℝ) (a b₁ c d : ℝ) : Prop where
  mass : ∀ i,0<m i
  disjoint : Apart u
  axes : coordinates x y z
  flat : ∀ i j,(u i-u j) ⬝ᵥ z=0
  hX : L.Holds (angle u x)
  hY : L.Holds (angle u y)
  base : area L.o L.a L.c (angle u x) (angle u y)≠0
  first : Comb (angle u x) (angle u y) (angle (force m u) x) a b₁
  second : Comb (angle u x) (angle u y) (angle (force m u) y) c d
  tilt : c≠0

namespace Pitch
variable (p : Pitch m u L x y z a b₁ c d)
include p

lemma quadratic (k : ℝ) : regular (a+k) (b₁+c) (d+k) := by
  rintro ⟨e,f,g⟩
  let X := angle u x
  let Y := angle u y
  let A := angle (force m u) x
  let B := angle (force m u) y
  obtain ⟨r,s,h,j⟩ := find_center p.tilt a
    (A L.o-a*X L.o+c*Y L.o) (B L.o-c*X L.o-a*Y L.o)
  have u₁ := p.first
  have u₂ := p.second
  rw [show b₁= -c by linarith] at u₁
  rw [show d=a by linarith] at u₂
  have av (i : ι) : A i=a*(X i-r)-c*(Y i-s) := by
    unfold A X Y at *
    linear_combination u₁ i L.o + h
  have bv (i : ι) : B i=c*(X i-r)+a*(Y i-s) := by
    unfold B X Y at *
    linear_combination u₂ i L.o + j
  have w : ∑ i,m i*((X i-r)^2+(Y i-s)^2)=0 := by
    apply mul_left_cancel₀ p.tilt
    rw [mul_zero,←torque m u x y r s,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change c*(m i*((X i-r)^2+(Y i-s)^2))=m i*((X i-r)*B i-(Y i-s)*A i)
    rw [av,bv];ring
  have f := Sail.constant m p.mass w
  apply p.base
  change area L.o L.a L.c X Y=0
  simp only [area,fun i=>(f i).1,sub_self,zero_mul]

end Pitch

end Sail
