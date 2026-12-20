module

public import Tern.Mean
public import Tern.Translate

@[expose] public section
noncomputable section
namespace Tern
open Set Filter Topology Four Tilt Harbor Ferry Brine
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
variable {n₀ n₁ : ℕ} {l r₀ r₁ : ℝ→ℝ}
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {D P Q R E : V ℝ} {l₁ l₂ : ℝ}
variable {k h₀ : ι} {e g₀ : Stern.Edge}
open Skiff Horizon Jetty
variable {ξ η : V ps} {α β γ : ps}
variable [Fintype ι]
variable {X₁ X₂ X₃:Quay.Path}
open Dune
local notation "cc" => (PowerSeries.constantCoeff (R:=ℝ))
local notation "dc" => (PowerSeries.coeff (R:=ℝ) 1)
variable {r μ s : ℝ}
variable {f₀ g : ℝ→V ℝ} {σ τ κ χ : ps}
local notation "hh" => (pc (1/2:ℝ))
open Moor
variable {M S J U₀ x₀' : ℝ} {e₁ e₂:Stern.Edge}
variable {l₀ l₃ y₂ y₃ r₂ r₃ : ℝ→ℝ} {π₀ π₁ π₂ π₃ μ₀ μ₁ μ₂ μ₃ : ps}
open Quay

lemma erase (a:Bare r₀ 0):Erased r₀ 3:=
  ((Erased.one (row_base a.start)).add a.next).add a.last

lemma flat_product (a:Bare r₀ 0) (h:row r₀ 3=0) (b:All r₁) :
    row (fun s=>r₁ s*r₀ s) 3=0 ∧ row (fun s=>r₀ s*r₁ s) 3=0:=by
  have z:= (erase a).lower a.all b
  rw [h,mul_zero] at z
  exact ⟨z,(show (fun s=>r₀ s*r₁ s)=(fun s=>r₁ s*r₀ s)
    from funext fun s=>mul_comm _ _) ▸ z⟩

lemma stable_tilt (p:Pair X₁) (r:Term X₁ e₁ e₂ d) (m:Bare (tilt X₁) 0)
    (z:row (tide X₁) 0=0) : row (tilt X₁) 3=0:=by
  obtain ⟨A,h,w,k,_⟩:=r.radius
  have i:All (Moor.impulse X₁):=r.spin
  have g:=((Brine.fixed 2).sub ((Brine.fixed 2).mul k))
  simp only [map_ofNat] at g
  have f:Jetty.Flow (Moor.impulse X₁)
      (fun s=>(2-2*radial X₁ s)*Moor.impulse X₁ s+tide X₁ s):=by
    refine (Jetty.Flow.cubic.mul p.ang).congr ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s k
    unfold Moor.impulse;field_simp;ring
  have y:0<cc (2-2*A):=by rw [map_sub,map_mul,map_ofNat,ray_zero w];norm_num
  have q:=Moor.delay g i r.top.all f y (Erased.one z)
  have b:row (ang X₁) 3=0:=by
    have e:(fun s=>Moor.impulse X₁ s/s^3) =ᶠ[atTop] ang X₁:=by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with s h
      unfold Moor.impulse;field_simp
    rw [←row_congr i.delay.all e,row_three i]
    exact q 0 (by decide)
  have l:=(erase m).drive m.all (shift_back r.spin).all p.tilt
  rw [b] at l
  apply Moor.positive (B:=pc ((3:ℕ)/3:ℝ)) (sub_eq_zero.mp l.symm)
  rw [PowerSeries.constantCoeff_C];norm_num

lemma steady (p:Look c z w f₀ f Z W N A)
    (e:row (tilt (twig c z w f Z W N)) 3=0) :
    Steady (axis z) Z W N:=by
  have b:=(Clear.pair_axis p).onto W
  have l:=(Clear.pair_axis p).onto N
  rw [const_dot,dotProduct_comm W Z,p.toView.flat,map_zero] at b
  rw [const_dot,p.toView.norm,map_zero] at l
  have s:=clear_tilt p
  refine ⟨p.line_read,b,?_,l⟩
  have k:(fun t=>(Z ⬝ᵥ axis z t)*tilt (twig c z w f Z W N) t) =ᶠ[atTop]
      pr W (axis z):=by
    filter_upwards [scaled_axis p.toDuo W,scaled_axis p.toDuo Z,p.scaled_ne] with t h g y
    change (Z ⬝ᵥ axis z t)*(scaled z W t/scaled z Z t)=W ⬝ᵥ axis z t
    rw [←mul_div_assoc,div_eq_iff y,h,g];ring
  rw [←row_congr (p.line_read.mul s.start).all k]
  exact (flat_product s e p.line_read.all).1

end Tern
