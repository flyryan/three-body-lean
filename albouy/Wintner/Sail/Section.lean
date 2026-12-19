module

public import Sail.Pitch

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

lemma split_dot (o : coordinates x y z) {h g : V ℝ} (e : h ⬝ᵥ z=0) :
    h ⬝ᵥ g=(h ⬝ᵥ x)*(g ⬝ᵥ x)+(h ⬝ᵥ y)*(g ⬝ᵥ y) := by
  calc
    _ = ((h ⬝ᵥ y) • y+(h ⬝ᵥ x) • x) ⬝ᵥ g :=
      congrArg (fun f=>f ⬝ᵥ g) (o h e)
    _ = _ := by
      rw [add_dotProduct,smul_dotProduct,smul_dotProduct,
        dotProduct_comm x g,dotProduct_comm y g,add_comm]
      rfl

namespace Pitch
variable (p : Pitch m u L x y z a b₁ c d)
include p

lemma normal (i : ι) : force m u i ⬝ᵥ z=0 := by
  simp only [force,sum_dotProduct,smul_dotProduct,p.flat,smul_zero,Finset.sum_const_zero]

lemma fit : L.res u=0 := by
  rw [L.by_column]
  intro k
  apply p.hX.both p.hY (p:=x k) (r:=y k)
  intro i j
  have w := p.axes (u i-u j) (p.flat i j)
  simp only [sub_dotProduct] at w
  simpa only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,angle,add_comm,mul_comm]
    using congrFun w k

lemma norms (i j : ι) :
    let h := (u j-u i)
    let g := (force m u j-force m u i)
    let r := angle u x j-angle u x i
    let s := angle u y j-angle u y i
    (h ⬝ᵥ h)=r^2+s^2 ∧ g ⬝ᵥ h=(a*r+b₁*s)*r+(c*r+d*s)*s ∧
      g ⬝ᵥ g=(a*r+b₁*s)^2+(c*r+d*s)^2 := by
  have v : (force m u j-force m u i) ⬝ᵥ z=0 := by rw [sub_dotProduct,p.normal,p.normal,sub_self]
  have A := p.first j i
  have B := p.second j i
  dsimp only
  simp only [angle] at A B
  refine ⟨(split_dot p.axes (p.flat j i)).trans ?_,(split_dot p.axes v).trans ?_,
    (split_dot p.axes v).trans ?_⟩ <;>
    simp only [angle,sq,sub_dotProduct,A,B]

end Pitch

end Sail
