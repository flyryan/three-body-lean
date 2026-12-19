module

public import Shadow.Bins

@[expose] public section
noncomputable section
namespace Shadow
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c : ℝ} {k : ℝ}

open Sail

local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {q' v' : ℝ → Row ι ℝ} {b' : Row ι ℝ} {n : V ℝ}

open Ridge
variable {A B : ι→ι→ℝ} {g : Profile} {D E : ι→ι→ps} {l : Profile → ps}

def atom (a b h r e : ℝ) (g : Profile) : Polynomial ℝ :=
  upper a b h r g + Horizon.curve g*tangent g*C e

lemma inscribe (d : Branch g (denom g) (invr g)) (a b h r e : ℝ) :
    (atom a b h r e g : ps)*invr g^7 =
    4*(steep g*pc a-px*(steep g*pc h))+
      ((steep g*pc a-5*(Horizon.angle g*pc a-px*(Horizon.angle g*pc h)))-
        px*(steep g*pc b-5*(Horizon.angle g*pc b-px*(Horizon.angle g*pc r))))+
        first g*invr g^5*pc e := by
  rw [atom,Polynomial.coe_add,add_mul,upper_head d,Polynomial.coe_mul,Polynomial.coe_mul,curve_series,tangent_series,coe_C]
  linear_combination first g*pc e*seventh d

lemma extinction {s k a b e : ℝ} {z : ℂ} (r₀ : z.im≠0)
    (q : aeval z (Horizon.curve g)=0)
    (p : aeval z (atom (s*a) (s*b) ((1+k*s)*a) ((1+k*s)*b) e g)=0) :
    a=0 ∧ b=0 := by
  rw [atom,map_add,map_mul,map_mul,q,zero_mul,zero_mul,add_zero] at p
  exact factor_upper r₀ q p

def adjust (m : ι→ℝ) (u : Row ι ℝ) (A B : ι→ι→ℝ) (l : Profile→ps) :=
  collect m u A l - px • collect m u B l

lemma surge_eq (m : ι→ℝ) (u b : Row ι ℝ) :
    surge m u b=(-3:ps) • adjust m u (pivot u b) (pivot (force m u) b) steep := by
  funext i j
  simp only [surge,adjust,collect,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,map_mul,
    lever,steep,tag,chart,pairs]
  ring

lemma rate_eq (m : ι→ℝ) (u b : Row ι ℝ) :
    surgeRate m u b=(-3:ps) • (collect m u (pivot u b) steep-
      (5:ps) • adjust m u (pivot u b) (pivot (force m u) b) Horizon.angle) := by
  funext i j
  simp only [surgeRate,adjust,collect,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,map_mul,
    lever,steep,Horizon.angle,tag,chart,pairs]
  ring

end Shadow
