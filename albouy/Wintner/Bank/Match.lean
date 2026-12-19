module

public import Bank.Partition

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

lemma pattern (d : Left m u b L x y z k a) (s : Separate m I q v u) (l : Gives m q u b) (e : ∀ᶠ t in atTop,leanOn (q t))
    (o : Offset m AX AY Z (angle b x) (angle b y) ρ 0 0 η) : Tones m u AX AY Z := by
  obtain ⟨_,_,w₁,w₂⟩ := rates d
  apply Sill.uniform d.deck d.quiet _ o.drift.center (by rw [link_comm]; exact o.drift.yzero)
  intro g w n r
  obtain ⟨α,J,p,t⟩ := frequency d.deck s l e n w n w
  rw [flow_level m _ UY]
  apply t.ruling d.deck (cell_respects _ _)
  intro i j i' j' r r' w _
  exact labels d.deck o w₁ w₂ p n t r r' w

lemma backward (d : Deck m u b L x y z k a)
    (o : Offset m AX AY Z (angle b x) (angle b y) ρ 0 0 η) (e : Mirror m AX AY Z τ) : Linked τ x false b := by
  apply Sill.linked d.axes d.norm d.xy d.xz
  · intro i j
    have h := o.P i j
    have h' := o.P (τ i) (τ j)
    simp only [Pi.sub_apply,zero_mul,add_zero,e.fix,e.keep] at h h'
    linear_combination h - h'
  · intro i j
    rw [o.B' i j,o.B' (τ i) (τ j),e.turn,e.turn]
    ring
  intro i j
  rw [d.tilt,d.tilt]
  exact south e i j

theorem above {G : ℝ} (N : 4<Fintype.card ι) (hG : 0<G) (hm : ∀ i,0<m i)
    (s : Separate (fun i=>G*m i) I q v u) (e : ∀ᶠ t in atTop,leanOn (q t))
    (np : ¬Plane I q) (d : Independent (fun i=>G*m i) u) :
    Oar.Symmetry m I q v := by
  by_contra f
  obtain ⟨b,L,x,y,z,k,a,d,l⟩ := Sill.failure N hG hm s e np d f
  obtain ⟨Z,ρ,η,o⟩ := alignment d s l e
  obtain ⟨τ,r⟩ := Sill.reflect d.deck N d.quiet (pattern d s l e o) (Bank.outside d o)
  have g := s.symmetric l L.o r.mass (Sill.velocity d.deck r) (backward d.deck o r)
  apply f
  refine ⟨τ,r.move,r.rev,fun i=>mul_left_cancel₀ hG.ne' (r.mass i),.inr ⟨x,false,d.deck.norm,g⟩,?_⟩
  intro t h i j
  constructor
  · rw [(g t h).1 i j,move_length]
  · rw [(g t h).2 i j,move_length]

end Bank
