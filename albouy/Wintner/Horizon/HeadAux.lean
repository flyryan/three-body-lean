module

public import Horizon.Operator

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {m : Label → ℝ} {I : Set ℝ} {q v : ℝ → Row Label ℝ}
  {u b : Row Label ℝ} {n x y : V ℝ}

variable {x y : ℝ → V ℝ} {X Y : V ps}

lemma Leads.plus (h : Leads x X) (k : Leads y Y) : Leads (fun s => x s + y s) (X+Y) :=
  fun i => (h i).add (k i)

lemma Leads.lift (h : Leads x X) (i : Label) :
    Head (fun s => liftV (x s) i) (liftV X i) := by
  cases i using Fin.cases
  · change Head (fun _ : ℝ => 0) 0
    simpa using head_const 0
  exact h _

lemma Leads.jump_at (h : Leads x X) (i j : Label) :
    Head (fun s => jump (x s) i j) (jump X i j) := (h.lift j).sub (h.lift i)

lemma Head.pow {f : ℝ → ℝ} {p : ps} (h : Head f p) (n : ℕ) :
    Head (fun t => f t ^ n) (p^n) := by
  induction n with
  | zero => simpa using (head_const 1)
  | succ n hn =>
    simp only [pow_succ]
    exact hn.mul h

lemma head_sum {ι : Type} (d : Finset ι) {f : ℝ → ι → ℝ} {p : ι → ps}
    (h : ∀ i∈d, Head (fun t => f t i) (p i)) :
    Head (fun t => ∑ i∈d, f t i) (∑ i∈d, p i) := by
  classical
  induction d using Finset.induction_on with
  | empty => simpa using head_const 0
  | @insert i s g ih =>
    simp only [Finset.sum_insert g]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j k => h j (Finset.mem_insert_of_mem k))

def Tracks (d : ℝ → Kernel ℝ) (D : Kernel ps) :=
  ∀ i j, Head (fun s => d s i j) (D i j)

lemma Tracks.action {D : Kernel ps} {d : ℝ → Kernel ℝ}
    (k : Tracks d D) (h : Leads x X) :
    Leads (fun s => act (d s) (x s)) (act D X) := by
  have a (i : Label) : Head (fun s => accel (d s) (x s) i) (accel D X i) :=
    head_sum _ (f:=fun t j => d t i j * jump (x t) i j)
      (p:=fun j => D i j*jump X i j) (fun j _ => (k i j).mul (h.jump_at i j))
  exact fun i => (a i.succ).sub (a 0)

end Horizon
