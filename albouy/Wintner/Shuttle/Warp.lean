module

public import Shuttle.Contest

@[expose] public section
noncomputable section
namespace Shuttle
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle
open Beam Finset Ridge Wake Sail Loom Shadow
open scoped Matrix Classical
variable {m X Y Z : Label → ℝ} {i j i' j' : Label} {P : Label→Label→ℝ}
  {L : Grid Label}

variable {u b : Row Label ℝ} {x y z : V ℝ} {k a d : ℝ} {h : Profile}
local notation "A₁" => (site m u x)
local notation "B₁" => (site m u y)
variable {q v : ℝ → Row Label ℝ} {I : Set ℝ}

variable {τ : Equiv.Perm Label} {o : Bool} {r s : ℝ}

structure Warp (m Y : Label→ℝ) (τ : Equiv.Perm Label) (o : Bool) : Prop where
  turn : Choice τ o
  same : ∀ i,m (τ i)=m i
  flip : ∀ i,Y (τ i)= -polarity o*Y i
  even : ∀ Z : Label→ℝ,(∑ i,m i*Z i)=0 → link m Y Z=0 →
      ∀ i,Z (τ i)=polarity o*Z i

namespace Warp
variable (w : Warp m Y τ o)
include w

lemma shift (t : Spot m X Y L) (V : Label→ℝ) :
    ∃ c : ℝ, ∀ i j,
      (V i-V j)-polarity o*(V (τ i)-V (τ j)) = c*(Y i-Y j) := by
  let A := level m V
  let l := link m Y A / link m Y Y
  have z : link m Y (A-l • Y)=0 := by
    rw [link_sub,sub_eq_zero]
    exact (div_mul_cancel₀ (link m Y A) t.positiveY.ne').symm
  have e : ∑ i,m i*(A-l • Y) i=0 := by
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,
      mul_left_comm (m _) l,sum_sub_distrib,←mul_sum,t.zeroY,mul_zero,sub_zero]
    exact at_mean t.mass V L.o
  refine ⟨2*l,fun i j=>?_⟩
  have r i : polarity o*A (τ i)=A i-2*l*Y i := by
    have u := w.even _ e z i
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,w.flip,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at u
    linear_combination polarity o*u + (A i-2*l*Y i)*polarity_sq o
  rw [←diff m _ i j,←diff m _ (τ i) (τ j),mul_sub,r,r]
  ring


end Warp

end Shuttle
