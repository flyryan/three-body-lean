module

public import Lath.Dual

@[expose] public section
noncomputable section
namespace Lath
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle
open Beam Finset Ridge Wake Sail Loom Shadow
open scoped Matrix Classical
open Pier
variable {m X Y Z T W : Label→ℝ} {i j : Label} {P : Label→Label→ℝ}
  {L : Grid Label}
variable {u b : Row Label ℝ} {x y z : V ℝ} {k a : ℝ} {g : Profile}
variable {q v : ℝ → Row Label ℝ} {I : Set ℝ}
variable {τ : Equiv.Perm Label} {o : Bool} {r s : ℝ}
local notation "A₁" => (site m u x)
local notation "B₁" => (site m u y)
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))

lemma vanish (v : ∑ i,m i*X i=0) (t : ∑ i,m i*Y i=0) (c : ℝ) :
    ∑ i,m i*(X-c • Y) i=0 := by
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,mul_left_comm (m _) c,
    sum_sub_distrib,←mul_sum,v,t,mul_zero,sub_zero]

lemma residual (p : Spot m X Y L) (q : ¬L.Holds W) :
    ∃ Z, Frame m X Y Z L ∧ coeff m Z W=1 := by
  let r := coeff m X W
  let s := coeff m Y W
  let Z := level m W-r • X-s • Y
  have b : Frame m X Y Z L := by
    refine ⟨p,?_,vanish (vanish (at_mean p.mass W 0) p.zeroX r) p.zeroY s,?_,?_⟩
    · intro a
      apply q
      intro i
      have v := a i
      rw [show Z=level m W-r • X-s • Y from rfl,Loom.Gap.cancel,Loom.Gap.cancel,p.hX i,p.hY i,mul_zero,
        mul_zero,sub_zero,sub_zero] at v
      simpa only [Grid.err,Ridge.diff] using v
    · simp only [Z,link_sub,p.normal,mul_zero,dot_mid p.zeroX,r,coeff,
        div_mul_cancel₀ _ p.positiveX.ne',sub_self]
    · rw [show Z=level m W-r • X-s • Y from rfl,link_sub,link_sub,link_comm m Y X,p.normal,
        mul_zero,sub_zero,dot_mid p.zeroY]
      rw [show s=link m Y W/link m Y Y from rfl,div_mul_cancel₀ _ p.positiveY.ne',sub_self]
  refine ⟨Z,b,?_⟩
  have t : link m Z Z=link m Z (level m W-r • X-s • Y) := rfl
  have e : link m Z Z=link m Z W := calc
    _=link m Z (level m W-r • X-s • Y) := t
    _=_ := by
      rw [link_sub,link_sub,link_comm m Z X,link_comm m Z Y,b.xz,b.yz,mul_zero,mul_zero,
        sub_zero,sub_zero,dot_mid b.zeroZ]
  rw [coeff,←e,div_self b.positiveZ.ne']

end Lath
