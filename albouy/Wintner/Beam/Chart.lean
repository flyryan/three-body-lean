module

public import Beam.Net

@[expose] public section
noncomputable section
namespace Beam
open Set Filter Topology Polynomial

open Four Tilt Horizon
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
variable {L : Grid ι} {Y : ι → ℝ} {W : Row ι ℝ}

def Grid.project (L : Grid ι) := Chords.draw L.a L.o L.c L.p L.r
def Grid.res (L : Grid ι) := ContinuousLinearMap.id ℝ (Row ι ℝ) - L.project

lemma Grid.distance (L : Grid ι) (W : Row ι ℝ) (i : ι) :
    L.res W i = W i - (W L.o+L.p i • (W L.a-W L.o)+L.r i • (W L.c-W L.o)) := rfl

lemma Grid.drop (L : Grid ι) (W : Row ι ℝ) (i : ι) (x : V ℝ) :
    L.res W i ⬝ᵥ x = L.err (angle W x) i := by
  simp only [L.distance,sub_dotProduct,add_dotProduct,smul_dotProduct,smul_eq_mul,err,angle]
  ring

lemma Grid.fixed (L : Grid ι) (W : Row ι ℝ) :
    L.res W=0 ↔ Chords.Model W L.a L.o L.c L.p L.r := by
  change W-L.project W=0 ↔ _
  rw [←Chords.draw_iff,sub_eq_zero]
  exact eq_comm

lemma Grid.closed (L : Grid ι) (W : Row ι ℝ) : L.res (L.project W)=0 := by
  rw [L.fixed]
  intro i
  simp only [project,Chords.draw_apply,L.a₁,L.a₂,L.c₁,L.c₂,L.o₁,L.o₂,zero_smul,one_smul]
  module

lemma Grid.by_column (L : Grid ι) (W : Row ι ℝ) :
    L.res W=0 ↔ ∀ i : Idx,L.Holds (fun j => W j i) := by
  have d (i : ι) (j : Idx) : L.res W i j=L.err (fun a => W a j) i := by
    simp only [L.distance,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,err]
    ring
  constructor
  · intro h i j
    rw [←d,h]
    rfl
  intro h
  funext i j
  rw [d,h j]
  rfl

lemma Net.rows (n : Net m u L x) (h : L.res W=0) :
    Chords.Placed (angle u x) (angle (force m u) x) W := by
  choose P Q g using fun i => n.affine ((L.by_column W).mp h i)
  exact ⟨P,Q,fun i j => by
    funext k
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,g k i j]
    ring⟩

omit [Fintype ι] in
lemma Grid.collection {J : Type} {S : Finset J} {f : J → ι → ℝ}
    (h : ∀ d∈S,L.Holds (f d)) (g : J → ℝ) :
    L.Holds (fun i=>∑ d∈S,f d i*g d) := by
  intro i
  simp only [err,←Finset.sum_sub_distrib,Finset.sum_mul]
  refine Finset.sum_eq_zero fun d e => ?_
  have b := h d e i
  unfold err at b
  linear_combination (g d)*b

end Beam
