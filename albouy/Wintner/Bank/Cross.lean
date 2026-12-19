module

public import Bank.Signal

@[expose] public section
noncomputable section
namespace Bank
open Set Filter Topology Polynomial

open Four hiding gap
open Tilt hiding pairs
open Horizon hiding cut Ready grav pivot_dot lever_dot angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r : ℝ} {i : ι}
open Sail
variable {g : Profile} {n : V ℝ}
open Shadow
open Tide hiding link
open Reef Foam

local notation "bk" => PowerSeries (PowerSeries ℝ)
local notation "bc" => (PowerSeries.C (R:=ps))
local notation "bx" => (PowerSeries.X (R:=ps))
local notation "atₑ" => (PowerSeries.coeff (R:=ps))
local notation "cz" => PowerSeries ℂ
local notation "zc" => (PowerSeries.C (R:=ℂ))
local notation "zx" => (PowerSeries.X (R:=ℂ))
local notation "atₓ" => (PowerSeries.coeff (R:=ℂ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
variable {Q W : Row ι bk} {K : ι→ι→bk} {C D : ι→bk} {R : Graph}
variable {α : ℂ} {h : Profile} {F H : bk}
variable {J : Row ι ℂ} {A B : ℂ} {N : ℕ}
variable {c₁ c₂ c₃ : ℤ}
local notation "ve" => (V bk)
local notation "vz" => (V cz)
variable {L : Grid ι} {k a : ℝ}
open Wake
open Inlet Shoal Loom
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {f w t : ps} {p : ℤ}
variable {Z T U : ι→ℝ} {i' j' : ι} {P : ι→ι→ℝ}
variable {t' : ℝ}
local notation "AX" => site m u x
local notation "AY" => site m u y
local notation "UX" => angle u x
local notation "UY" => angle u y
variable {τ : Equiv.Perm ι}
open Sill
variable {ρ β γ η : ℝ}
variable {E F₀ F₁ F₂ G₀ H₀ : ι→ps} {M : ι→ι→ps}
variable {n₀ n₁ : ℕ}
local notation "op" => Pier.D
local notation "R₀" => Pier.ray
variable {A₁ A₂ B₁ B₂ C₁ : ι→bk}
variable {P₀ B₀ : ι→bk} {j : ι}
variable {f₁ f₂ f₃ : ps} {ν₁ ν₂ : Profile→ℝ}
variable {r₀ : Profile→ps}
variable {r₁ r₂ : ℝ}
local notation "TY" => (Z+β • AY)

set_option maxHeartbeats 600000 in
lemma second_edge {X Y Z f d w s L P Q t R B A : ps}
    (x : X^2*L^2=P) (y : Y^2*L^2=Q) :
    (-3*(2*d*X*A+(f*X+Z)^2+(2*s*Y*B+(w*Y)^2)+R*Y^2)*(L*t)^5+
      15*(d*X*(f*X+Z)+s*Y*(w*Y))^2*(L*t)^7)*Y=
    (-6*d*t^5)*(X*Y*L^5*A)+(-6*s*Q*t^5)*(L^3*B)+
    (-3*(f^2*P+(w^2+R)*Q)*t^5+15*(d*f*P+s*w*Q)^2*t^7)*(L^3*Y)+
    (-6*f*t^5+30*(d*f*P+s*w*Q)*d*t^7)*(X*Y*L^5*Z)+
    (-3*(t^5-5*P*(d^2*t^7)))*(Y*Z^2*L^5) := by
  rw [←x,←y]
  ring

def generic (a k : ℝ) (z : V ℝ) (g : Profile) (f w : ps) :=
  -3*(f^2*pc (left a k g)+(w^2+pc (z ⬝ᵥ z)⁻¹)*pc (portionY a k g))*invr g^5+
    15*(evenPart a k g f w)^2*invr g^7

def exotic (a k : ℝ) (g : Profile) (f w : ps) :=
  -6*f*invr g^5+30*evenPart a k g f w*R₀ a*invr g^7

def tracer (m : ι→ℝ) (u : Row ι ℝ) (T : ι→ℝ) (g : Profile) (i j : ι) :=
  if tag m u i j=g then (T j-T i)^2*(len (u j-u i))⁻¹^5 else 0

lemma tracer_eq (T : ι→ℝ) (h : tag m u i j=g) :
    pc (tracer m u T g i j)=pc (T j-T i)^2 * pc (len (u j-u i))⁻¹^5 := by
  simp only [tracer,h,↓reduceIte,map_mul,map_pow]

def traceWeight (a k : ℝ) (g : Profile) :=
  invr g^5-5*pc (left a k g)*(R₀ a^2*invr g^7)

def crossEdge (m : ι→ℝ) (u : Row ι ℝ) (x y z : V ℝ) (a k : ℝ)
    (P B : ι→bk) (T : ι→ℝ) (g : Profile) (f w : ps) : ι→ι→ps :=
  (-6*R₀ a*invr g^5) • pure (Loom.N m u x y g) (layer P 2)+
  (-6*R₀ k*pc (portionY a k g)*invr g^5) • pure (stripe m u g) (layer B 2)+
  generic a k z g f w • prodR (stripe m u g) (site m u y)+
  exotic a k g f w • prodR (Loom.N m u x y g) T+
  (-3*traceWeight a k g) • prodR (tracer m u T g) (site m u y)

end Bank
