module

public import Beam.Grid

@[expose] public section
noncomputable section
namespace Beam
open Set Filter Topology Polynomial

open Four Tilt Horizon
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
variable {X Y Z : ι → ℝ} {a c o i : ι} {L : Grid ι}

def Comb (X Y Z : ι → ℝ) (p r : ℝ) : Prop :=
  ∀ i j,Z i-Z j=p*(X i-X j)+r*(Y i-Y j)

lemma Comb.read {p r : ℝ} (k : Comb X Y Z p r) (σ : Label → ι) :
    cut σ Z=p • cut σ X+r • cut σ Y := by
  funext i
  exact k _ _

lemma Grid.Holds.diff (h : L.Holds X) (i j : ι) :
    X i-X j=(X L.a-X L.o)*(L.p i-L.p j)+(X L.c-X L.o)*(L.r i-L.r j) := by
  have a := h i
  have b := h j
  unfold Grid.err at a b
  linear_combination a-b

lemma Grid.Holds.both {p r : ℝ} (f : L.Holds X) (g : L.Holds Y) (l : Comb X Y Z p r) :
    L.Holds Z := by
  intro i
  rw [err,l i L.o,l L.a L.o,l L.c L.o]
  have a := f i
  have b := g i
  unfold err at a b
  linear_combination p*a+r*b

lemma Grid.Holds.join (x : L.Holds X) (y : L.Holds Y) (z : L.Holds Z)
    (u : area L.o L.a L.c X Y ≠ 0) :
    ∃ p r,Comb X Y Z p r := by
  refine ⟨area L.o L.a L.c Z Y/area L.o L.a L.c X Y,
    area L.o L.a L.c X Z/area L.o L.a L.c X Y,fun i j=>?_⟩
  rw [x.diff i j,y.diff i j,z.diff i j]
  field_simp
  unfold area
  ring

lemma Grid.rescale (x : L.Holds X) (y : L.Holds Y)
    (u : X L.a≠X L.o) (h : area L.o L.a L.c X Y=0) :
    ∃ r,∀ i j,Y i-Y j=r*(X i-X j) := by
  refine ⟨(Y L.a-Y L.o)/(X L.a-X L.o),fun i j => ?_⟩
  rw [y.diff i j,x.diff i j]
  field_simp [sub_ne_zero.mpr u]
  unfold area at h
  linear_combination (L.r i-L.r j)*h

lemma area_ne_left (w : area o a c Y Z≠0) : a≠o := by
  rintro rfl
  simp [area] at w

end Beam
