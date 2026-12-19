module

public import Horizon.Project

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {I : Set ℝ}
  {q v : ℝ → Row ι ℝ} {u : Row ι ℝ}

variable {b : Row ι ℝ} {n : V ℝ} {s : ℝ}

namespace Separate
variable (f : Separate m I q v u)
include f

lemma tides {r : ℕ} (w : ∀ j, Ready r (height q n s j)) (i : ι) :
    Ready r (tide m q n s i) := by
  let e := fun j t => m j*(len (atScale q t j-atScale q t i))⁻¹^3
  exact ready_sum _ (u:=fun j t => e j t*(height q n s j t-height q n s i t))
    fun j _ => (known_term m (f.positions r) f.away i j).ready.mul ((w j).sub (w i))

lemma heights (l : Gives m q u b) (a : ∀ i, u i ⬝ᵥ n=s) (r : ℕ) :
    ∀ i, Ready r (height q n s i) := by
  induction r with
  | zero => exact fun i => ready_zero (l.normal_limit a i)
  | succ r ih => exact fun i => (f.normal l a i).step (f.tides ih i)

lemma normal_head (l : Gives m q u b) (a : ∀ i, u i ⬝ᵥ n=s) (i : ι) :
    Head (height q n s i) (PowerSeries.C (b i ⬝ᵥ n)) :=
  (f.normal l a i).lead (fun r => f.tides (f.heights l a r) i)

lemma normal_speed (l : Gives m q u b) (a : ∀ i, u i ⬝ᵥ n=s) (i : ι) :
    Head (fun t => t*vert v n s i t) 0 :=
  (f.normal l a i).lead_speed (fun r => f.tides (f.heights l a r) i)

end Separate

end Horizon
