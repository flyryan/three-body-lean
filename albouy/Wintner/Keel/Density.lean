module

public import Keel.Flip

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

omit p u₀ in
lemma light {t : ℝ} (s : Apart (q t)) (ht : 0<t) (n : e.1≠e.2) :
    0<base (atScale q t) e := by
  rw [base,atScale,Pi.smul_apply,Pi.smul_apply,←smul_sub,norm_scale _ (inv_pos.mpr ht)]
  exact mul_pos (inv_pos.mpr ht) (len_pos (sub_ne_zero.mpr (s _ _ n.symm)))

omit p u₀ in
lemma ratio {A B x y z c D t : ℝ} {F : Loft.Dot}
    (h : 0<A) (j : 0<B) (k : 0<D)
    (l : Loft.plus F x y z t=(A/D)^2)
    (r : Loft.minus F x y z t=(B/D)^2) :
    2*Loft.piece F (-c*D⁻¹^3*3*y) x y z t = c*(A⁻¹^3-B⁻¹^3) := by
  have v := Loft.shift F x y z t (l.symm ▸ sq_pos_of_pos (div_pos h k))
    (r.symm ▸ sq_pos_of_pos (div_pos j k))
  rw [l,r,rr,rr,Real.sqrt_sq (div_pos h k).le,Real.sqrt_sq (div_pos j k).le,
    inv_div,inv_div] at v
  simp only [div_eq_mul_inv,mul_pow] at v
  have f := pow_ne_zero 3 k.ne'
  unfold Loft.piece
  rw [inv_pow]
  apply mul_left_cancel₀ f
  linear_combination 2*c*v +
    (-6*c*y*(F.j t*x+F.l t*z)*Loft.sweep F x y z t)*(mul_inv_cancel₀ f)

lemma channel (T : Label→ℝ) (d : ∑ i,m i*T i=0) (r : link m B₁ T=0)
    {t : ℝ} (s : Apart (q t)) (ht : 0<t) (e : Slot) :
    2*Loft.piece met (bias m u T B₁ e) (xs e) (ys e) (zs e) t =
      tap m T B₁ e * stone (atScale q t) e.1 e.2 +
      tap m T B₁ (turn τ e)*stone (atScale q t) (τ e.1) (τ e.2) := by
  rw [turn,anti u₀.warp d r,neg_mul,←sub_eq_add_neg,←mul_sub]
  by_cases n : e.1=e.2
  · simp [bias,Loft.piece,tap,n]
  exact ratio (light s ht n) (light (e:=turn τ e) s ht (fun j=>n (τ.injective j)))
    (positive u₀.deck n) (length p u₀ n t) (other p u₀ n t)

end Keel
