module

public import LineGuard.OrderFour

@[expose] public section
noncomputable section
namespace LineGuard
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {n k : ℕ} {s : ps}
variable {ν t : ℝ}

open EqualStep Tilt Four Strait Beam
variable {m : Label→ℝ} {o i j : Label} {x y z : V ℝ}
  {q v : ℝ→Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {α β γ σ ρ δ c r t p : ℝ}

variable {j₂ j₃ : ℝ}
variable {l a w : ℝ} {P L N : Label→ps} {J : Label→Label→ps}

namespace Ledger
variable (pg : Ledger m j₂ j₃ l a β δ t p w J P L N)
include pg
local notation "X₀" => (sites j₂ j₃)
local notation "T₀" => (shape δ t)

local notation "M₀" => (gravity m X₀)
local notation "Y₀" => (p • X₀ + T₀)
local notation "F₂" => (act m (coeffEdge J 2))
local notation "F₃" => (act m (coeffEdge J 3))

lemma force_three (g : Balanced m j₂ j₃ l) (e : β=0) :
    F₃ X₀ = (-3:ℝ) • M₀ (rowAt P 3) + (-3:ℝ) • pair m X₀ Y₀ (rowAt L 2) := by
  have hv (i j : Label) : m j*coeffEdge J 3 i j*gap X₀ i j =
      -3*(m j*baseEdges X₀ i j*gap (rowAt P 3) i j)+
      -3*(m j*tilt X₀ Y₀ i j*gap (rowAt L 2) i j) := by
    by_cases z:i=j
    · simp [z,gap]
    rw [mul_assoc,pg.edge_third z (pg.n2 g) e]
    ring
  have h (i : Label) : accel m (coeffEdge J 3) X₀ i =
      -3*accel m (baseEdges X₀) (rowAt P 3) i +
      -3*accel m (tilt X₀ Y₀) (rowAt L 2) i := by
    simp only [accel,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _=>hv i j
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,pair,gravity,act_entry,h]
  ring

lemma p4 (e : β=0) :
    rowAt P 4=(a/12) • (M₀ (rowAt P 3)+F₃ X₀-(2*l) • rowAt P 3) := by
  rw [four pg.first,pg.p0,pg.p1,pg.p2,pg.force_one,pg.base,gravity,e]
  simp only [mul_zero,zero_mul,zero_div,zero_smul,map_zero]
  module

lemma n5 (g : Balanced m j₂ j₃ l) (e : β=0) :
    rowAt N 5=(a/20) • (M₀ (rowAt N 4)+F₃ X₀-(5*l) • rowAt N 4) := by
  rw [five pg.third,pg.n0,pg.n1,pg.n2 g,pg.force_one,pg.base,gravity,e]
  simp only [mul_zero,zero_smul,map_zero]
  module

lemma tail5 (g : Balanced m j₂ j₃ l) (e : β=0) :
    rowAt (tailZ β p P L N) 5=(a^2/144) • (M₀ (F₂ X₀) + l • F₂ X₀) +
      (a^2/20) • pair m X₀ Y₀ (M₀ Y₀ + l • Y₀) := by
  rw [tail_coeff, front_coeff,pg.n5 g e,pg.p4 e,pg.force_three g e,
    pg.n4 g,pg.n3 g,pg.p3,pg.p2,pg.l2,e]
  simp only [mul_zero,zero_mul,zero_div,zero_smul,map_zero,add_zero,zero_add,
    sub_zero,map_add,map_sub,map_smul]
  module

end Ledger

end LineGuard
