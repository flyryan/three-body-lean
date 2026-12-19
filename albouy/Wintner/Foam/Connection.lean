module

public import Foam.Surf

@[expose] public section
noncomputable section
namespace Foam
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding grav pivot_dot lever_dot angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
open Sail
local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {g : Profile} {n : V ℝ}
open Shadow

variable {ω : ps}
def Strip (z : ps) (f : ℝ→ι→ℝ) (a : ι→dp) :=
  ∀ i,Lifted z (fun t=>f t i) (a i)

variable {f f' : ℝ→ι→ℝ} {A B : ι→dp} {F : ℝ→ι→ι→ℝ} {D : ι→ι→dp}

omit [Fintype ι] in
lemma Strip.sum (a : Strip ω f A) (b : Strip ω f' B) :
    Strip ω (fun t=>f t+f' t) (A+B) := fun i=>(a i).add (b i)

omit [Fintype ι] in
lemma Strip.projection (a : Strip ω f A) (σ : Label→ι) :
    JetV ω (fun t=>cut σ (f t)) (cut σ A) :=
  fun i=>(a (σ i.succ)).sub (a (σ 0))

lemma Strip.action (a : Strip ω f A) (k : Jointly ω F D) :
    Strip ω (fun t=>sheet (F t) (f t)) (sheet D A) :=
  fun i=>Lifted.sum univ (f:=fun t j=> F t i j * (f t j-f t i))
    (s:=fun j=>D i j * (A j-A i))
    fun j _=>(k i j).mul ((a j).sub (a i))

omit [Fintype ι] in
lemma Strip.rewrite (a : Strip ω f A) (p : ∀ᶠ t in atTop, f t=f' t) : Strip ω f' A :=
  fun i=>(a i).congr (p.mono fun _ l=>congrFun l i)

lemma constant_jet (z : ps) (x : V ℝ) :
    JetV z (fun _=>x) (couple (constV x) 0) := fun i => Lifted.fixed z (x i)

namespace Visit
variable (d : Visit m I q v u b g)
include d

local notation "Dye" => dye m u g

lemma pose (x : V ℝ) (i : ι) :
    Lifted (denom g) (fun t=>angle (atScale q t) x i)
      (dual (shifted m u x i) (pc (angle Dye x i))) := by
  refine ((d.pos i).dot (constant_jet _ x)).pair (first_column d.first x i) ?_
  rw [couple_dot,dotProduct_zero,zero_add,const_dot]
  rfl

lemma motion (x : V ℝ) (i : ι) :
    Lifted (denom g) (fun t=>angle (v t) x i)
      (dual (col (angle u x) i) 0) := by
  refine ((d.vel i).dot (constant_jet _ x)).pair (second_column d.first x i) ?_
  rw [couple_dot,dotProduct_zero,zero_dotProduct,zero_add]

lemma rise (e : ∀ i,u i ⬝ᵥ z=r) (i : ι) :
    Lifted (denom g) (height q z r i) (dual (col (angle b z) i) 0) :=
  (still _ (d.first.normal d.base e i) (Shadow.tide_lead d.first d.base e i)
    (calm d.first i b z)).1

lemma fall (e : ∀ i,u i ⬝ᵥ z=r) (i : ι) :
    Lifted (denom g) (fun t=>t*vert v z r i t) 0 :=
  (still _ (d.first.normal d.base e i) (Shadow.tide_lead d.first d.base e i)
    (calm d.first i b z)).2
end Visit

end Foam
