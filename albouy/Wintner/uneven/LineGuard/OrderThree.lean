module

public import LineGuard.Second
public import LineGuard.EdgeRows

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

lemma force_one (v : Vec ℝ) :
    act m (coeffEdge J 1) v=(-3*β) • pair m X₀ T₀ v := by
  rw [act_congr (t:=(-3*β) • tilt X₀ T₀)
    (fun _ _ d=>pg.edge_first d),act_scale]
  rfl

lemma p2 : rowAt P 2=(-a*β) • M₀ T₀+(a*β*l/2) • T₀ := by
  rw [two pg.first,pg.p0,pg.p1,pg.base,pg.force_one,tilt_x,map_smul]
  change (a/2) • (β • M₀ T₀ + (-3*β) • M₀ T₀ + l • β • T₀) = _
  module

lemma n3 (g : Balanced m j₂ j₃ l) :
    rowAt N 3=(-a*β/2) • M₀ T₀ := by
  rw [three pg.third,pg.n0,pg.n1,pg.n2 g,pg.force_one,tilt_x,map_zero,map_zero]
  module

lemma arm1 : rowAt (arm p L N) 1=T₀ := by
  rw [arm_coeff,pg.l1,pg.n1,add_sub_cancel_left]

lemma front0 : rowAt (front β p P L N) 0=X₀ := by
  rw [front_coeff,arm_coeff,pg.p0,pg.l0,pg.n0,smul_zero,sub_zero,smul_zero,sub_zero]

lemma front1 : rowAt (front β p P L N) 1=0 := by
  rw [front_coeff,pg.arm1,pg.p1,sub_self]

lemma tail3 (g : Balanced m j₂ j₃ l) :
    rowAt (tailZ β p P L N) 3=(a*β) • M₀ T₀ := by
  rw [tail_coeff,front_coeff,pg.n3 g,pg.p2,pg.fork g]
  module

lemma principal (g : Balanced m j₂ j₃ l) :
    bracket X₀ T₀ (rowAt (tailZ β p P L N) 3)=0 ∧
    bracket X₀ T₀ (rowAt (tailZ β p P L N) 4)+
       bracket X₀ (rowAt (arm p L N) 2) (rowAt (tailZ β p P L N) 3)=0 ∧
    (β=0 → bracket X₀ T₀ (rowAt (tailZ β p P L N) 5)+
       bracket X₀ (rowAt (arm p L N) 2) (rowAt (tailZ β p P L N) 4)=0) := by
  have h₀ : rowAt (tailZ β p P L N) 0=0 := by
    funext i
    simpa [tailZ,rowAt] using pg.third.start i
  have hv:= low_volume pg.front1
    (show rowAt (arm p L N) 0=0 by rw [arm_coeff,pg.l0,pg.n0,smul_zero,sub_zero])
    h₀ (by rw [tail_coeff,pg.n1,pg.front0,sub_self])
    (by rw [tail_coeff,pg.n2 g,pg.front1,sub_zero]) pg.still
  rw [pg.front0,pg.arm1] at hv
  exact ⟨hv.1,hv.2.1,fun h=>hv.2.2 (by rw [pg.tail3 g,h,mul_zero,zero_smul])⟩

end Ledger

end LineGuard
