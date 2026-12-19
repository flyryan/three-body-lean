module

public import Pier.Raise

@[expose] public section
noncomputable section
namespace Pier
open Set Filter Topology Polynomial

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
open Horizon Foam
open scoped Classical
variable {g : Profile} {a k : ℝ} {F G H R B U V : ps}

structure Block where
  x : ℝ → ℝ
  y : ℝ → ℝ
  z : ℝ → ℝ

def Block.act (R A : Block) (t : ℝ) :=
  R.x t * A.x t + R.y t * A.y t + R.z t * A.z t

variable {P B N R S : Block} {β γ : ℝ} {f : ℝ → ℝ}

def Run (f : ℝ → ℝ) (R A : Block) :=
  ∃ v, Normal f v (R.act A) 0

structure Start (P B N : Block) (a k β γ : ℝ) : Prop where
  pxs : Head (fun t => P.x t/t) (ray a)
  pys : Head P.y (pc β)
  pzs : Head P.z 1
  bxs : Head B.x (pc γ)
  bys : Head (fun t => B.y t/t) (ray k)
  bzs : Head B.z 0
  nxs : Head (fun t => t*N.x t) 0
  nys : Head N.y 1
  nzs : Head (fun t => t*N.z t) 0
  plane : ∀ᶠ t in atTop, P.x t * (B.y t*N.z t-B.z t*N.y t) -
      P.y t * (B.x t*N.z t-B.z t*N.x t) +
      P.z t * (B.x t*N.y t-B.y t*N.x t)=0

structure Drift (B N R S : Block) (γ : ℝ) : Prop where
  bx : ∃ v,Normal B.x v (R.act B) γ
  bz : Run B.z S B
  nx : Run N.x R N
  nz : Run N.z S N
  xx : ∃ F, Head R.x F
  xz : ∃ F, Head R.z F
  zx : Head S.x 0
  zz : ∃ F, Head S.z F

lemma Run.up {n : ℕ} (h : Run f R B) (hn : 0<n)
    (k : Head (fun t=>t^(n-1)*R.act B t) F) :
    ∃ G, Head (fun t=>t^n*f t) G ∧ D n (D (n+1) G)=F := by
  obtain ⟨v,s⟩ := h
  refine twice k hn ?_ s.pos s.stop s.start
  filter_upwards [s.vel,eventually_gt_atTop (0:ℝ)] with t e p
  convert e using 1
  rw [show n+1=n-1+2 by omega,pow_add]
  field_simp

lemma Run.zero {n : ℕ} (h : Run f R B) (hn : 0<n)
    (k : Head (fun t=>t^(n-1)*R.act B t) 0) :
    Head (fun t=>t^n*f t) 0 := by
  obtain ⟨G,g,s⟩ := h.up hn k
  have w : G=0 := by
    ext j
    have e := congrArg (PowerSeries.coeff j) s
    rw [D_coeff,D_coeff,map_zero] at e
    rw [map_zero]
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by positivity))).resolve_left
      (by positivity)
  exact w ▸ g

end Pier
