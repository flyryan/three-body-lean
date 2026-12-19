module

public import Tide.Balance
public import Foam.Still

@[expose] public section
noncomputable section
namespace Tide
open Set Filter Topology Polynomial
open Foam Horizon Reef
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
local notation "bk" => PowerSeries (PowerSeries ℝ)
local notation "bc" => (PowerSeries.C (R:=ps))
local notation "bx" => (PowerSeries.X (R:=ps))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
local notation "atₑ" => (PowerSeries.coeff (R:=ps))

local notation "cz" => PowerSeries ℂ
local notation "zc" => (PowerSeries.C (R:=ℂ))
local notation "zx" => (PowerSeries.X (R:=ℂ))
local notation "atₓ" => (PowerSeries.coeff (R:=ℂ))
variable {b A B : ℂ} {p q : ℤ} {c : ℝ} {z f g : ps} {R : Graph}
variable {F H U : bk} {F' H' : cz} {n : ℕ}
local notation "der" => (PowerSeries.derivative (R:=ps))
local notation "derZ" => (PowerSeries.derivative (R:=ℂ))
variable {q v h : ℝ → ℝ} {r a : ℝ} {Q W : bk}
lemma horizontal (s : Trend q v h r a) (u : Read (fun t=>q t/t) Q)
    (w : Read v W) (k : Read h F) : Balance 0 Q W F := by
  constructor
  · intro n
    have z : ∀ᶠ x in atTop, HasDerivAt (fun t=>q t/t) ((v x-q x/x)/x) x := by
      filter_upwards [s.pos,eventually_gt_atTop 0] with x p i
      convert p.div (hasDerivAt_id' x) i.ne' using 1
      field_simp
    have l := u.derive (w.sub u) z (by simpa using s.limit.1.sub s.approach) n
    rw [map_sub,map_add,map_natCast,map_one] at l
    push_cast
    linear_combination l
  · intro n
    have l := w.derive k.shift s.vel (by simpa using k.shift.head.lim) n
    rw [PowerSeries.coeff_succ_X_mul,map_add,map_natCast,map_one] at l
    push_cast
    linear_combination l

lemma vertical (s : Normal q v h r) (u : Read q Q)
    (w : Read (fun t=>t*v t) W) (k : Read h F) : Balance 1 Q W F := by
  have m : Tendsto (fun t=>t*v t) atTop (𝓝 0) := by simpa using (s.lead_speed k.full).lim
  constructor
  · intro n
    have l := u.derive w s.feed m n
    rw [map_add,map_natCast,map_one] at l
    push_cast
    linear_combination l
  · intro n
    have z : ∀ᶠ x in atTop, HasDerivAt (fun t=>t*v t) ((x*v x+h x/x)/x) x := by
      filter_upwards [s.vel,eventually_gt_atTop 0] with x p i
      convert (hasDerivAt_id' x).mul p using 1
      field_simp
    have l := w.derive (w.add k.shift) z (by
      simpa using m.add k.shift.head.lim) n
    rw [map_add,PowerSeries.coeff_succ_X_mul,map_add,map_natCast,map_one] at l
    push_cast
    linear_combination l

end Tide
