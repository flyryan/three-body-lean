module

public import LineGuard.OrderThree
public import LineGuard.Higher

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
local notation "F₁" => (act m (coeffEdge J 1))
local notation "F₂" => (act m (coeffEdge J 2))

lemma force_two : F₂ X₀ =
    (-3:ℝ) • M₀ (rowAt P 2) + (6*β^2-3/2) • pair m X₀ T₀ T₀ +
    (-3*p) • M₀ T₀ + (-3/2*(p^2+w)) • M₀ X₀ := by
  let E := (-3:ℝ) • tilt X₀ (rowAt P 2) + (6*β^2-3/2) • warp X₀ T₀ +
    (-3*p) • tilt X₀ T₀ + (-3/2*(p^2+w)) • baseEdges X₀
  rw [act_congr (t:=E) (fun _ _ d=>pg.edge_second d)]
  dsimp only [E]
  simp only [act_add,act_scale,warp_x]
  change (-3:ℝ) • pair m X₀ (rowAt P 2) X₀ + _ + (-3*p) • pair m X₀ T₀ X₀ + _ = _
  rw [tilt_x,tilt_x]
  rfl

lemma arm3 :
    rowAt (arm p L N) 3=(a/6) • (M₀ (rowAt (arm p L N) 2)+F₁ T₀) := by
  rw [arm_coeff,three pg.second,three pg.third,pg.base,pg.l0,pg.n0,map_zero,
    pg.n1,pg.l1,map_add,map_smul,arm_coeff,map_sub,map_smul,gravity]
  module

lemma p3 :
    rowAt P 3=(a/6) • (M₀ (rowAt P 2)+β • F₁ T₀+F₂ X₀) := by
  rw [three pg.first,pg.base,pg.p0,pg.p1,map_smul]
  rfl

lemma n4 (g : Balanced m j₂ j₃ l) :
    rowAt N 4=(a/12) • (M₀ (rowAt N 3)+F₂ X₀-(2*l) • rowAt N 3) := by
  rw [four pg.third,pg.base,pg.n0,pg.n1,pg.n2 g,map_zero,map_zero,gravity]
  module

lemma tail4 (g : Balanced m j₂ j₃ l) :
    rowAt (tailZ β p P L N) 4=
      (-a/12) • F₂ X₀ + (5*a^2*β/24) • M₀ (M₀ T₀) + (a^2*β*l/12) • M₀ T₀ := by
  rw [tail_coeff,front_coeff,pg.n4 g,pg.p3,pg.arm3,pg.n3 g,pg.fork g,pg.p2]
  simp only [map_smul,map_add]
  module

end Ledger

end LineGuard
