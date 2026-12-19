module

public import Keel.Density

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

variable (h : Separate m I q v u)
include h

lemma pair (T : Label→ℝ) (d : ∑ i,m i*T i=0) (r : link m B₁ T=0) :
    Loft.feed met (bias m u T B₁) xs ys zs =ᶠ[atTop] entry m T B₁ q := by
  filter_upwards [h.late,eventually_gt_atTop (0:ℝ)] with t i j
  apply mul_left_cancel₀ (show (2:ℝ)≠0 by norm_num)
  have v := Lath.change m T B₁ τ (fun e=>stone (atScale q t) e.1 e.2)
  rw [Loft.feed,mul_sum,entry,tapped _ _ _ (stone_even _),two_mul]
  conv_rhs => rhs;rw [v]
  rw [←sum_add_distrib]
  exact sum_congr rfl (fun e _=>channel p u₀ T d r (h.run.apart t i) j e)

lemma blocks (c : ∀ᶠ t in atTop, leanOn (q t)) (f : coeff m Z (angle b x)=1)
    (l : Gives m q u b) :
    proj m B₁ x b=0 ∧ proj m A₁ y b=0 := by
  have j := start p u₀ h l f c
  have e := Loft.ready j ((z ⬝ᵥ z)⁻¹)
  apply Loft.aligned j (drift p u₀ h l)
    (c:=(z ⬝ᵥ z)⁻¹) (X:=xs) (Y:=ys) (Z:=zs)
    (W:=bias m u A₁ B₁) (W':=bias m u Z B₁)
    (s:=bins m u) (l:=share a k) (t:=group m u)
  exact ⟨assigned u₀.deck e _,assigned u₀.deck e _,fun _ w=>balance p u₀ w,
    branches h,active p u₀,pair p u₀ h _ p.zeroX ((link_comm _ _ _).trans p.normal),
    pair p u₀ h _ p.zeroZ p.yz⟩

end Keel
