module

public import Crown.Labels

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

def weight (x y _z : ℝ) := (Real.sqrt (x^2+y^2))⁻¹^3*y

include p in
lemma square (h : Apart u) (i j : ι) (d : i≠j) :
    Real.sqrt ((U j-U i)^2+(T j-T i)^2)=len (u j-u i) := by
  rw [←(p.coordinate h i j).1,Real.sqrt_sq (len_pos (sub_ne_zero.mpr (h j i d.symm))).le]

include p in
lemma read (h : Apart u) (e : list r s i j) (a : ι) :
    shell U T Z' m weight r s a=rows m u (tag m u i j) (angle u y) a := by
  unfold shell rows actOn sliceSum
  apply sum_congr rfl
  intro k' _
  unfold atom
  by_cases z' : list r s a k'
  · have n : a≠k' := fun v=>z'.height (congrArg _ v)
    rw [ite_eq_left z',ite_eq_left ((correspond p h e).mpr z'),weight,
      square p h a k' n]
    unfold tall interaction
    rw [diff,mul_assoc]
  rw [ite_eq_right z',ite_eq_right (mt (correspond p h e).mp z'),mul_zero]

include p in
lemma responses (g : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) : Test U T Z' m weight := by
  refine ⟨fun i y=>False.elim ((g.run.mass i).ne' y),?_,?_,?_⟩
  · intro a b c; simp [weight]
  · intro a b c d _
    have z := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg a)
      (sq_pos_of_ne_zero d))
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero z.ne')) d
  intro i j h r s
  by_cases w : ∃ i j,list r s i j
  · obtain ⟨d,a,t⟩ := w
    have n := p.linear g l e (tagged m u d a) ((p.split g.away d a).mpr ⟨t.height,t.side⟩)
    obtain ⟨k',z⟩ := n.scalar (Ridge.sym m u _) g.run.mass
    rw [read p g.away t,read p g.away t]
    change rows m u _ _ _+rows m u _ _ _=0
    unfold rows
    rw [z,z,←mul_add]
    change k'*(T i+T j)=0
    rw [h.north,add_neg_cancel,mul_zero]
  push Not at w
  simp [shell,atom,w]

end Crown
