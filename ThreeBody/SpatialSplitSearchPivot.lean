module

public import ThreeBody.SpatialSplitSearchBudget

/-! # Only one grid point can lie between the decimal bounds for the critical split -/
@[expose] public section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace SplitSearch
open Rarity.Arc Rarity.MassBand Rarity.MassProbe
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}
variable {a d f w h z l o p : ℝ}
variable {m D X R : ℝ}
variable {L H P U A B J : ℕ}

open Transfer (part)

/-- Every index strictly below this pivot lies to the left of the optimum.
Every admissible index strictly above it lies to the right. -/
def pivot (n : ℕ) := min (n*Opt.fractionDigits/10^60+1) (n/2)

lemma pivot_range (hn : 2≤n) : 1≤pivot n ∧ pivot n≤n/2 := by
  unfold pivot
  omega

lemma lower_grid {d z : ℕ} (hn : 0<n) (hd : 0<d) (hi : i≤n*z/d) :
    part n i≤(z:ℝ)/d := by
  have h := (Nat.mul_le_mul_right d hi).trans (Nat.div_mul_le_self _ _)
  rw [part,div_le_div_iff₀ (by positivity) (by positivity),mul_comm (z:ℝ)]
  exact_mod_cast h

lemma upper_grid {d z : ℕ} (hn : 0<n) (hd : n≤d) (hi : n*z/d+1 < i) :
    ((z:ℝ)+1)/d<part n i := by
  have hp := hn.trans_le hd
  have h := Nat.lt_div_mul_add (a:=n*z) hp
  have hx := Nat.mul_le_mul_right d (show n*z/d+2 ≤ i by omega)
  have hy : (z+1)*n < i*d := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm z]
    rw [Nat.add_mul] at hx
    omega
  rw [part,div_lt_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hy

lemma west (h : Optimal D X) (hn : 2≤n) (hi : i<pivot n) :
    part n i<X := by
  have hu : i≤n*Opt.fractionDigits/10^60 := by unfold pivot at hi;omega
  have hf := lower_grid (show 0<n by omega) (by norm_num) hu
  apply lt_of_le_of_lt _ h.bounds.2.1
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using hf

lemma east (h : Optimal D X) (hn : 2≤n) (hd : n≤10^60) (hu : i≤n/2)
    (hi : pivot n < i) : X<part n i := by
  have hr : n*Opt.fractionDigits/10^60+1 < i := by unfold pivot at hi;omega
  have hf := upper_grid (show 0<n by omega) hd hr
  apply h.bounds.2.2.trans
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using hf

end SplitSearch
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
