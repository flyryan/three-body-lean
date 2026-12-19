module

public import Sill.Cancel
public import Horizon.Symmetric

@[expose] public section
noncomputable section
namespace Sill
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
variable {X Y : ι → ℝ} {r : ℝ} {i j : ι}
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
variable {Q W : Row ι bk} {K : ι→ι→bk} {C D : ι→bk} {c : ℝ} {R : Graph}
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
variable {s : ℝ}
variable {τ : Equiv.Perm ι}
local notation "DX" => skew τ 1 (angle b x)
local notation "DY" => skew τ (-1) (angle b y)
omit [Fintype ι] in
lemma Mirror.neg (e : Mirror m X Y Z τ) (i : ι) (T : ι→ℝ) :
    skew τ 1 T (τ i)= -skew τ 1 T i := by
  simp only [skew,e.rev,one_mul,neg_sub]

omit [Fintype ι] in
lemma linked (e : coordinates x y z) (n : x ⬝ᵥ x=1) (p : x ⬝ᵥ y=0) (h : x ⬝ᵥ z=0)
    (i : ∀ i j,angle b x i-angle b x j=angle b x (τ i)-angle b x (τ j))
    (j : ∀ i j,angle b y i-angle b y j= -(angle b y (τ i)-angle b y (τ j)))
    (k : ∀ i j,angle b z i-angle b z j= -(angle b z (τ i)-angle b z (τ j))) :
    Linked τ x false b := by
  intro l t
  apply sub_eq_zero.mp
  have sx : (b l-b t-move x false (b (τ l)-b (τ t))) ⬝ᵥ x=0 := by
    rw [sub_dotProduct,Crown.even _ n,sub_dotProduct,sub_dotProduct]
    exact sub_eq_zero.mpr (i l t)
  have sy : (b l-b t-move x false (b (τ l)-b (τ t))) ⬝ᵥ y=0 := by
    rw [sub_dotProduct,Crown.shadow _ _ p,sub_dotProduct,sub_dotProduct]
    exact sub_eq_zero.mpr (j l t)
  have sz : (b l-b t-move x false (b (τ l)-b (τ t))) ⬝ᵥ z=0 := by
    rw [sub_dotProduct,Crown.shadow _ _ h,sub_dotProduct,sub_dotProduct]
    exact sub_eq_zero.mpr (k l t)
  exact (e _ sz).trans (by rw [sx,sy,zero_smul,zero_smul,zero_add])

variable (d : Deck m u b L x y z k a) (e : Mirror m (site m u x) (site m u y) Z τ)
include d e

omit d in
lemma south (i j : ι) : UY i-UY j= -(UY (τ i)-UY (τ j)) := by
  rw [←Ridge.diff m UY,←Ridge.diff m UY]
  change AY i-AY j= -(AY (τ i)-AY (τ j))
  rw [e.turn,e.turn];ring

lemma velocity : Linked τ x false u := by
  apply linked d.axes d.norm d.xy d.xz _ (south e) _
  · intro i j
    rw [←Ridge.diff m UX,←Ridge.diff m UX]
    exact (congrArg₂ (·-·) (e.fix i) (e.fix j)).symm
  intro i j
  simp only [angle,←sub_dotProduct,d.flat,neg_zero]

lemma offset (w : ∀ i,DX i=0) (p : ∀ i j,DY i-DY j=0) : Linked τ x false b := by
  apply linked d.axes d.norm d.xy d.xz
  · intro i j
    simp only [skew,one_mul] at w
    exact congrArg₂ (·-·) (sub_eq_zero.mp (w i)) (sub_eq_zero.mp (w j))
  · intro i j
    have q := p i j
    simp only [skew,neg_one_mul] at q
    linear_combination q
  intro i j
  rw [d.tilt,d.tilt]
  exact south e i j

lemma symmetry (s : Separate m I q v u) (o : Gives m q u b)
    (t : ∀ᶠ t in atTop,leanOn (q t)) (q' : Quiet m u y) (j : mixed h) (n : h∈bins m u)
    (w : Z=rows m u h UX) (u₀ : ¬L.Holds Z) :
    ∀ t∈I,Linked τ x false (q t) ∧ Linked τ x false (v t) := by
  obtain ⟨a,l⟩ := clean d s o t q' j n w e u₀
  have v := (motions d e s o t q' j n w).1
  have k : Tones m u AX AY Z := w.symm ▸ force_bands d s o t q' j n
  have h := discard d e q' k u₀ (T:=DX) (fun i=>e.neg i _)
    (fun _ f g=>response d w j q' n g f a v)
  exact s.symmetric o L.o e.mass (velocity d e) (offset d e h l)

end Sill
