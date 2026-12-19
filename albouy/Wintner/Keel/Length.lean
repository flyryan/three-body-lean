module

public import Keel.Positive

@[expose] public section
noncomputable section
namespace Keel
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle
open Beam Finset Ridge Wake Sail Loom Shadow
open scoped Matrix Classical
open Pier
variable {m X Y Z T W : Label→ℝ} {i j : Label} {P : Label→Label→ℝ}
  {L : Grid Label}
variable {u b : Row Label ℝ} {x y z : V ℝ} {k a : ℝ} {g : Profile}
variable {q v : ℝ → Row Label ℝ} {I : Set ℝ}
variable {τ : Equiv.Perm Label} {o : Bool} {r s : ℝ}
local notation "A₁" => (site m u x)
local notation "B₁" => (site m u y)
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))

open Lath
variable {e : Slot}

variable (p : Frame m (site m u x) (site m u y) Z L)
variable (u₀ : Shuttle.Special m u b L x y z k a τ o)
include p u₀

local notation "P₀" => (Lath.trace m A₁ B₁ Z x q)
local notation "B₀" => (Lath.trace m A₁ B₁ Z y q)
local notation "N₀" => (Lath.trace m A₁ B₁ Z z q)
local notation "met" => (Loft.metric ((z ⬝ᵥ z)⁻¹) P₀ B₀ N₀)
local notation "xs" => (along u A₁)
local notation "ys" => (along u B₁)
local notation "zs" => (along u Z)

omit u₀ in
lemma arm (q : ℝ→Row Label ℝ) (w : V ℝ) (e : Slot) (t : ℝ) :
    Loft.axis (Lath.trace m A₁ B₁ Z w q) (xs e) (ys e) (zs e) t =
      ((q t e.2-q t e.1) ⬝ᵥ w)/base u e := by
  rw [sub_dotProduct]
  change _=(angle (q t) w e.2-angle (q t) w e.1)/_
  rw [p.split (angle (q t) w) e.2 e.1]
  simp only [Loft.axis,Lath.trace,proj,along,div_eq_mul_inv]
  ring

lemma length (n : e.1≠e.2) (t : ℝ) :
    Loft.plus met (xs e) (ys e) (zs e) t =
    (base (atScale q t) e / base u e)^2 := by
  rw [Loft.identity (unit u₀.deck n),arm p,arm p,arm p,div_pow (base (atScale q t) e),
    show base (atScale q t) e ^2 = (t⁻¹)^2*((q t e.2-q t e.1) ⬝ᵥ (q t e.2-q t e.1)) by
      simp only [base,len_sq,atScale,Pi.smul_apply,←smul_sub,smul_dotProduct,
        dotProduct_smul,smul_eq_mul]
      ring,
    Lath.euclidean u₀.deck (q t e.2-q t e.1)]
  simp only [div_eq_mul_inv,inv_pow]
  ring

end Keel
