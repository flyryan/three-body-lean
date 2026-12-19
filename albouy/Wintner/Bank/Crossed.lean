module

public import Bank.Cross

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

set_option maxHeartbeats 500000 in
lemma edge2 (d : Deck m u b L x y z k a) (l : Field m u b x y z k a P₀ B₀ C K)
    (h : Stray AX T (layer P₀ 1) f) (v : Wave AY (layer B₀ 1) w) (e : tag m u i j=g) :
    (2:ps)*edgeR (kernelR K 2) (liftR AY) i j =
      crossEdge m u x y z a k P₀ B₀ T g f w i j := by
  by_cases r : j=i
  · subst j
    simp [edgeR,prodR,crossEdge,pure]
  rw [edgeR,←mul_assoc,kernel₂ l,bump,curve2,h j i,v j i]
  simp only [crossEdge,Pi.smul_apply,Pi.add_apply,smul_eq_mul,pure,prodR,map_mul,
    stripe_val e,N_val e,tracer_eq _ e,liftR,generic,exotic,evenPart,traceWeight,e]
  rw [←map_sub,mul_comm (pc (T j-T i)^2*_),←mul_assoc (pc (AY j-AY i))]
  exact second_edge (left_val d e r) (right_val d e r)

def crossValue (m : ι→ℝ) (u : Row ι ℝ) (x y z : V ℝ) (a k : ℝ)
    (P B : ι→bk) (T : ι→ℝ) (g : Profile) (f w : ps) : ι→ps :=
  (-6*R₀ a*invr g^5) • opR m (Loom.N m u x y g) (layer P 2)+
  (-6*R₀ k*pc (portionY a k g)*invr g^5) • opR m (stripe m u g) (layer B 2)+
  generic a k z g f w • liftR (flow m (stripe m u g) (site m u y))+
  exotic a k g f w • liftR (flow m (Loom.N m u x y g) T)+
  (-3*traceWeight a k g) • liftR (flow m (tracer m u T g) (site m u y))

lemma emit (m : ι→ℝ) (u : Row ι ℝ) (x y z : V ℝ) (a k : ℝ)
    (P B : ι→bk) (T : ι→ℝ) (g : Profile) (f w : ps) :
    Yields m u g (crossEdge m u x y z a k P B T g f w)
      (crossValue m u x y z a k P B T g f w) := by
  have tr : ∀ i j,tag m u i j ≠ g→tracer m u T g i j=0 :=
    fun i j l=>by simp [tracer,l]
  exact (((((yields_real (nus m u x y g) (layer P 2)).times _).both
    ((yields_real (mask m u g) (layer B 2)).times _)).both
      ((yields_base (mask m u g) (site m u y)).times _)).both
        ((yields_base (nus m u x y g) T).times _)).both ((yields_base tr _).times _)

end Bank
