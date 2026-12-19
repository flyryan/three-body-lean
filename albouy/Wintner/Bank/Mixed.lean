module

public import Bank.Offset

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
open Sill
variable {ρ β γ η : ℝ}

omit [Fintype ι] in
lemma use_axis (w : L.Holds X) (p : axial X Z) : L.Holds Z := by
  obtain ⟨c,r⟩ := p
  exact w.both w (p:=c) (r:=0) (by intro i j;rw [r i,r j];ring)

lemma rescale_flow (p : Spot m X Y L)
    (c : L.Holds (flow m P X)) (d : L.Holds (flow m P Y)) (e : L.Holds Z) :
    L.Holds (flow m P Z) := by
  obtain ⟨r,s,g⟩ := p.hX.join p.hY e p.base
  exact c.both d (p:=r) (r:=s) (by intro i j;rw [portion g,portion g];ring)

lemma excess (P : ι→ι→ℝ) (T Z : ι→ℝ) (i : ι) :
    flow m P (T-Z) i=flow m P T i-flow m P Z i := by
  simpa using flow_sub m P T Z 1 i

variable (d : Left m u b L x y z k a)
include d

lemma exchangeX (w : g∈bins m u) : axial AY (flow m (Loom.N m u x y g) AX) := by
  obtain ⟨t,r⟩ := parallel_y d w
  rw [discount] at r
  rw [flow_level m _ UX]
  exact ⟨(1-portionY a k g)*t,fun i=>by rw [N_x d.deck,r,mul_assoc]⟩

lemma exchangeY (w : g∈bins m u) : axial AX (flow m (Loom.N m u x y g) AY) := by
  obtain ⟨t,r⟩ := parallel_x d w
  rw [discount] at r
  rw [flow_level m _ UY]
  exact ⟨portionY a k g*t,fun i=>by rw [N_y d.deck,r,mul_assoc]⟩

lemma residual (o : Offset m AX AY Z (angle b x) (angle b y) ρ β γ η) :
    L.Holds (Z-angle (L.res b) x) := by
  have h : L.Holds (angle (L.project b) x) := by
    intro i
    rw [←L.drop,L.closed]
    simp
  have t := (around d.deck).hX.both (around d.deck).hY o.P
  apply h.both t (p:=1) (r:=-1)
  intro i j
  change Z i-((b i-(L.project b) i) ⬝ᵥ x)-(Z j-((b j-(L.project b) j) ⬝ᵥ x))=_
  simp only [Pi.sub_apply,angle,sub_dotProduct]
  ring

lemma touch (s : Separate m I q v u) (l : Gives m q u b) (e : ∀ᶠ t in atTop,leanOn (q t))
    (o : Offset m AX AY Z (angle b x) (angle b y) ρ β γ η) (w : g∈bins m u) :
    L.Holds (flow m (Loom.N m u x y g) Z) := by
  by_cases p : mixed g
  · obtain ⟨_,_,_,c⟩ := d.deck.companion s l e d.horiz
    have h := clue d.deck c d.horiz w p
    have j := around d.deck
    have y := rescale_flow j (use_axis j.hY (exchangeX d w)) (use_axis j.hX (exchangeY d w))
      (residual d o)
    exact y.both h (p:=1) (r:=1) (by intro i j; rw [excess,excess];ring)
  have f : Loom.N m u x y g=0 := by
    funext i j
    by_cases r : tag m u i j=g
    · have t : ¬mixed (tag m u i j) := r.symm ▸ p
      rw [oblique_iff d.deck] at t
      by_cases h : UX j=UX i
      · simp [Loom.N,r,h]
      have a : UY j=UY i := Classical.byContradiction fun a=>t ⟨h,a⟩
      simp [Loom.N,r,a]
    simp [Loom.N,r]
  intro i
  simp [Grid.err,f,flow]

lemma cancel (s : Separate m I q v u) (l : Gives m q u b) (e : ∀ᶠ t in atTop,leanOn (q t))
    (o : Offset m AX AY Z (angle b x) (angle b y) ρ β γ η) (w : g∈bins m u) :
    flow m (Loom.N m u x y g) Z=0 := by
  have j : Drift m AX AY (flow m (Loom.N m u x y g) Z) := by
    refine ⟨Loom.balance (alternate _ _ _ _ _) _ _,?_,?_⟩
    · rw [Loom.symmetry (alternate _ _ _ _ _)]
      exact (exchangeX d w).link_mul _ _ (by rw [link_comm]; exact o.drift.yzero)
    rw [Loom.symmetry (alternate _ _ _ _ _)]
    exact (exchangeY d w).link_mul _ _ (by rw [link_comm]; exact o.drift.xzero)
  exact funext (j.scalar (around d.deck) (touch d s l e o w))

end Bank
