module

public import Bank.Angles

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

def evenPart (a k : ℝ) (g : Profile) (f w : ps) :=
  R₀ a*f*pc (left a k g)+R₀ k*w*pc (portionY a k g)

def edgePart (a k β γ : ℝ) (g : Profile) :=
  (R₀ a*pc β+R₀ k*pc γ)*pc (portionY a k g)

omit [Fintype ι] in
lemma side (Y Z : ι→ℝ) (β : ℝ) (i j : ι) :
    pc ((Z+β • Y) j-(Z+β • Y) i)=pc (Z j-Z i)+pc β*pc (Y j-Y i) := by
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_sub,map_mul]
  ring

lemma edge1 (d : Deck m u b L x y z k a) (l : Field m u b x y z k a P₀ B₀ C K)
    (h : Stray AX TY (layer P₀ 1) f) (v : Split AX AY (layer B₀ 1) (pc γ) w) (e : tag m u i j=g) :
    edgeR (kernelR K 1) (liftR AY) i j =
      ((-3*invr g^5) • (evenPart a k g f w • prodR (stripe m u g) AY+
        edgePart a k β γ g • prodR (stripe m u g) AX+
        R₀ a • prodR (Loom.N m u x y g) Z)) i j := by
  by_cases r : j=i
  · subst j
    simp [edgeR,prodR]
  rw [edgeR,kernel₁ l,bump,h j i,v j i,side]
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,
    prodR,map_mul,stripe_val e,N_val e,liftR,evenPart,edgePart,e]
  rw [←map_sub]
  have p := first_edge (left_val d e r) (right_val d e r)
    (d:=R₀ a) (s:=R₀ k) (β:=pc β) (γ:=pc γ) (f:=f) (w:=w) (t:=invr g)
    (Z:=pc (Z j-Z i))
  rw [add_comm (w*_) (pc γ*_)] at p
  exact p

lemma yield1 (d : Deck m u b L x y z k a) (l : Field m u b x y z k a P₀ B₀ C K)
    (h : Stray AX TY (layer P₀ 1) f) (v : Split AX AY (layer B₀ 1) (pc γ) w) (w₁ : Rate m u AX ν₁)
    (w₂ : Rate m u AY ν₂) (b₁ : g∈bins m u)
    (u₀ : flow m (Loom.N m u x y g) Z=0) :
    Yields m u g (edgeR (kernelR K 1) (liftR AY))
      (((-3*invr g^5)*(edgePart a k β γ g)*pc (ν₁ g)) • liftR AX+
       ((-3*invr g^5)*(evenPart a k g f w)*pc (ν₂ g)) • liftR AY) := by
  have l₁ := (w₁.value b₁).times (edgePart a k β γ g)
  have l₂ := (w₂.value b₁).times (evenPart a k g f w)
  have l₃ := (yields_base (nus m u x y g) Z).times (R₀ a)
  apply (((l₂.both l₁).both l₃).times (-3*invr g^5)).congr
  · exact fun _ _ e=>edge1 d l h v e
  funext i
  simp only [u₀,Pi.add_apply,Pi.smul_apply,smul_eq_mul,liftR,Pi.zero_apply,map_zero]
  ring

end Bank
