module

public import Loft.Group

@[expose] public section
noncomputable section
namespace Loft
open Set Filter Topology Polynomial

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
open Horizon Foam Pier
open scoped Classical
variable {g : Profile} {a k : ℝ} {F G H R B U V : ps}

variable {P B N R S : Block} {β γ : ℝ} {f : ℝ → ℝ}

variable (d : Start P B N a k β γ) (e : Drift B N R S γ)

variable {c x y z h : ℝ}

variable {m : Dot} {u v : ℝ → ℝ}
variable (r : Ready m a k F) (j : Head (size m (x^2)) (poly g))

open Finset
variable {ι : Type} [Fintype ι] {i : ι} {t : ι→Profile}
  {s : Finset Profile} {p l : Profile → ℝ} {X Y Z W : ι→ℝ}

variable {W' : ι→ℝ}


structure Conditions (m : Dot) (X Y Z W W' : ι→ℝ) (s : Finset Profile)
    (l : Profile→ℝ) (t : ι→Profile) (R S : Block) : Prop where
  left : Assign m X W s l t
  right : Assign m X W' s l t
  zeros : ∀ g∈s, total t W' X g = 0
  good : ∀ g∈s, BranchOK g
  pos : ∃ g∈s,mixed g ∧ 0<total t W X g ∧ 0<l g
  upper : feed m W X Y Z =ᶠ[atTop] R.y
  lower : feed m W' X Y Z =ᶠ[atTop] S.y
variable (cond : Conditions (metric c P B N) X Y Z W W' s l t R S)
include d e cond

lemma equal (w : Head (fun v=>v*S.y v) 0) (q : γ=0) : β=0 := by
  subst γ
  have b := ready d c
  have h : tilt a k β 0=pc β*ray a := by rw [tilt,map_zero,zero_mul,add_zero]
  have u := (one b cond.left Y Z).congr (f:=fun v=>v*feed (metric c P B N) W X Y Z v)
    (g:=fun v=>v*R.y v) (cond.upper.mono fun _ i => congrArg _ i)
  have v := (two b cond.right cond.zeros Y Z (second_l d e c w) h).congr
    (g:=fun v=>v^2*S.y v) (cond.lower.mono fun _ i => congrArg _ i)
  obtain ⟨g,tg,i,j,w⟩ := cond.pos
  refine Pier.limit s (total t W X) l (total t W' Z) β a cond.good tg i j w ?_ rfl
    (equalize d e u v)
  rw [mul_sum]
  refine sum_congr rfl (fun g _=>?_ )
  rw [h,Pier.first]
  ring

theorem aligned : β=0 ∧ γ=0 := by
  have w := (vanishing (ready d c) cond.right cond.zeros Y Z).congr
    (g:=fun v=>v*S.y v) (cond.lower.mono fun _ i => congrArg _ i)
  have q := vanish d e w
  exact ⟨equal d e cond w q,q⟩

end Loft
