module

public import Shadow.Passage
public import Shadow.Offset

@[expose] public section
noncomputable section
namespace Shadow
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
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c : ℝ} {k : ℝ}

open Sail

local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {q' v' : ℝ → Row ι ℝ} {b' : Row ι ℝ} {n : V ℝ}

lemma simplify_sheet (P H : ι→ι→ps) (X : ι→ps) :
    sheet (board P H) (duoCol X 0)=duoCol (sheet P X) (sheet H X) := by
  funext i
  apply TrivSqZeroExt.ext <;>
    simp only [duoCol,sheet,board,primal,tangent_part,fst_sub,snd_sub,fst_sum,snd_sum,
      fst_mul,DualNumber.snd_mul,Pi.zero_apply,sub_self,mul_zero,zero_add]

lemma projected (σ : Label→ι) (P H : ι→ι→ps) (X : ι→ps) :
    cut σ (sheet (board P H) (duoCol X 0))=couple (cut σ (sheet P X)) (cut σ (sheet H X)) := by
  rw [simplify_sheet,clip]

open Ridge
variable (p : Crown.Frame m u b x y z k)
include p

lemma curve (σ : Label→ι) (P H : ι→ι→ps) :
    cut σ (sheet (board P H) (duoCol (shifted m u y) 0)) =
    dual (1-px*pc k) 0 • couple (cut σ (sheet P (col (angle u y))))
      (cut σ (sheet H (col (angle u y)))) := by
  rw [projected]
  simp only [varied p.rate,map_zero,mul_zero,sub_zero,zero_smul,zero_add,cut_scale,
    couple_mul]

lemma change_plane (σ : Label→ι) (P H : ι→ι→ps) :
    cut σ (sheet (board P H) (duoCol (col (angle b z)) 0)) =
    couple (cut σ (sheet P (col (angle u y)))) (cut σ (sheet H (col (angle u y)))) := by
  rw [projected,shared_sheet p.tilt,shared_sheet p.tilt]

end Shadow
