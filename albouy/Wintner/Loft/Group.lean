module

public import Loft.Sort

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

variable (a₀ : Assign m X W s l t)
include r a₀

lemma one (Y Z : ι→ℝ) :
    Head (fun v=>v*feed m W X Y Z v)
      (∑ g∈s,pc (total t W X g)*(F*invr g^5)) := by
  rw [total,←sort (PowerSeries.C (R:=ℝ)) _ (fun g=> F*invr g^5) a₀.belongs]
  simp only [feed,mul_sum]
  apply head_sum
  intro i _
  by_cases k : W i=0
  · simpa [piece,k] using head_const 0
  exact piece_head r (a₀.root i k) (W i) (Y i) (Z i)

variable (c₀ : ∀ g∈s,total t W X g=0)
include c₀
lemma vanishing (Y Z : ι→ℝ) : Head (fun v=>v*feed m W X Y Z v) 0 := by
  have z : ∑ g∈s,pc (total t W X g)*(F*invr g^5)=0 :=
    sum_eq_zero (fun g q=>by rw [c₀ g q,map_zero,zero_mul])
  exact z ▸ one r a₀ Y Z

lemma two (Y Z : ι→ℝ) (b : Head (fun v=>v^2*m.l v) (pc β))
    (h : F=pc β*ray a) :
    Head (fun v=>v^2*feed m W X Y Z v)
      (pc β * ∑ g∈s,second a (l g) (total t W Z g) g) := by
  have e (v : ℝ) : ∑ i,takeOut m (W i) (X i) (l (t i)) v = 0 :=
    clean (fun i=>W i*X i) (fun g=>m.j v*pureSize m (l g) v) a₀.belongs c₀
  have w : (pc β * ∑ g∈s,second a (l g) (total t W Z g) g)=
      ∑ i, pc (W i*Z i) * (pc β * (invr (t i)^5-
        5*pc (l (t i))*((ray a)^2*invr (t i)^7))) := by
    rw [sort (PowerSeries.C (R:=ℝ)) (fun i=>W i*Z i) (fun g=>
      pc β*(invr g^5-5*pc (l g)*((ray a)^2*invr g^7))) a₀.belongs,mul_sum]
    exact sum_congr rfl fun g _=>mul_left_comm _ _ _
  rw [w]
  have y : (fun v=>v^2*feed m W X Y Z v)=
      (fun v=>∑ i,v^2*(piece m (W i) (X i) (Y i) (Z i) v -
        takeOut m (W i) (X i) (l (t i)) v)) := by
    funext v
    rw [←mul_sum,sum_sub_distrib,e,sub_zero,feed]
  rw [y]
  apply head_sum
  intro i _
  by_cases j : W i=0
  · simpa [piece,takeOut,j] using head_const 0
  rw [←a₀.through i j]
  exact delta r (a₀.root i j) b h (W i) (Y i) (Z i)

end Loft
