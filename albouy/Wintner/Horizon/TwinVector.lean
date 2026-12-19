module

public import Horizon.Twin

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "dp" => DualNumber ps
open TrivSqZeroExt

def couple (x y : V ps) : V dp := fun i => dual (x i) (y i)
def twinK (d e : Kernel ps) : Kernel dp := fun i j => dual (d i j) (e i j)
def PairV (x y : ℝ → V ℝ) (a : V dp) := ∀ i, Twin (fun t => x t i) (fun t => y t i) (a i)
def PairK (x y : ℝ → Kernel ℝ) (a : Kernel dp) :=
  ∀ i j, Twin (fun t => x t i j) (fun t => y t i j) (a i j)

variable {q q' v v' w w' : ℝ→V ℝ} {x y z : V dp} {a b : V ps}

lemma PairV.add (l : PairV q q' x) (p : PairV v v' y) :
    PairV (fun t => q t+v t) (fun t => q' t+v' t) (x+y) :=
  fun i => (l i).add (p i)

lemma PairV.sub (l : PairV q q' x) (p : PairV v v' y) :
    PairV (fun t => q t-v t) (fun t => q' t-v' t) (x-y) :=
  fun i => (l i).sub (p i)

lemma PairV.dot (l : PairV q q' x) (p : PairV v v' y) :
    Twin (fun t => q t ⬝ᵥ v t) (fun t => q' t ⬝ᵥ v' t) (x ⬝ᵥ y) := by
  simp only [Matrix.vec3_dotProduct]
  exact (((l 0).mul (p 0)).add ((l 1).mul (p 1))).add ((l 2).mul (p 2))

lemma PairV.cross (l : PairV q q' x) (p : PairV v v' y) :
    PairV (fun t => q t ⨯₃ v t) (fun t => q' t ⨯₃ v' t) (x ⨯₃ y) := by
  intro i
  fin_cases i
  · exact ((l 1).mul (p 2)).sub ((l 2).mul (p 1))
  · exact ((l 2).mul (p 0)).sub ((l 0).mul (p 2))
  exact ((l 0).mul (p 1)).sub ((l 1).mul (p 0))

lemma PairV.det (l : PairV q q' x) (p : PairV v v' y) (f : PairV w w' z) :
    Twin (fun t => tri (q t) (v t) (w t)) (fun t => tri (q' t) (v' t) (w' t)) (tri x y z) :=
  l.dot (p.cross f)

lemma PairV.lift (h : PairV q q' x) (i : Label) :
    Twin (fun t => liftV (q t) i) (fun t => liftV (q' t) i) (liftV x i) := by
  cases i using Fin.cases
  · change Twin (fun _ => 0) (fun _ => 0) (0:dp)
    simpa using Twin.nat 0
  exact h _

lemma PairV.jump_at (h : PairV q q' x) (i j : Label) :
    Twin (fun t => jump (q t) i j) (fun t => jump (q' t) i j) (jump x i j) :=
  (h.lift j).sub (h.lift i)

lemma PairK.action {D : Kernel dp} {d d' : ℝ → Kernel ℝ}
    (k : PairK d d' D) (h : PairV q q' x) :
    PairV (fun s => act (d s) (q s)) (fun s => act (d' s) (q' s)) (act D x) := by
  have a (i : Label) : Twin (fun s => accel (d s) (q s) i) (fun s => accel (d' s) (q' s) i)
      (accel D x i) :=
    Twin.sum _ (f:=fun t j => d t i j * jump (q t) i j)
      (g:=fun t j => d' t i j * jump (q' t) i j)
      (s:=fun j => D i j*jump x i j) (fun j _ => (k i j).mul (h.jump_at i j))
  exact fun i => (a i.succ).sub (a 0)

end Horizon
