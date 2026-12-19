module

public import Foam.Tiers

@[expose] public section
noncomputable section
namespace Foam
open Set Filter Topology Polynomial

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
open Horizon
variable {p q : Deck} {f g : ℝ → ℝ} {s t u v : ps} {n : ℕ}

/-- Second row of the logarithmic fit follows from a primitive estimate.
One may not differentiate a little-o estimate directly. -/
theorem Layer.derive (a : Layer f s t) (b : Layer g u v)
    (d : ∀ᶠ x in atTop, HasDerivAt f (g x/x) x) (l : Tendsto g atTop (𝓝 0)) :
    v = δ s - t - tick t := by
  ext n
  obtain ⟨q,h,_,w⟩ := b n
  have key : 0=0 → q 0=0 := fun _ => (h.origin l).trans (map_zero _)
  obtain ⟨c,o⟩ := h.lift (r:=0) (g:=f) key (by omega) (by simpa only [pow_zero,div_one] using d)
  simp only [pow_zero,one_mul] at o
  obtain ⟨p,k,r,z⟩ := (a.sub (fixed c)) n
  have eq : derivative (p (n+1)) - C ((n+1:ℕ):ℝ) * p (n+1)=q (n+1) := by
    rw [k.unique o (n+1) le_rfl]
    simpa only [liftOp,Nat.add_zero] using primitive_eq (n+1) (by omega) (q (n+1))
  have j := congrArg (fun y : ℝ[X] => y.coeff n) eq
  rw [coeff_sub,coeff_derivative,coeff_C_mul,r _ le_rfl,z n le_rfl,w n le_rfl,
    sub_zero,map_sub,PowerSeries.coeff_C] at j
  simp at j
  rw [map_sub,map_sub,tick_coeff,PowerSeries.coeff_derivative]
  linear_combination -j

end Foam
