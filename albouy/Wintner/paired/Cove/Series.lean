module

public import Cove.Second

@[expose] public section
noncomputable section
namespace Cove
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
omit [Fintype ι] in
lemma mass_positive (p:∀i,0<m i) (o i:ι) : 0<share m o i:=
  div_pos (p _) (add_pos (p _) (p _))

lemma shape_grid (p:Photo Z W N X Y) (P Q:V ℝ) (a b:ℝ):
    Room (len (Y-X)) (piece Z W a X P) (piece Z W b Y Q):=by
  have h:N ⬝ᵥ (Y-X)=0:=by rw [dotProduct_sub,p.two,p.one,sub_zero]
  have e:=p.toView.coordinates h
  rw [dotProduct_sub,dotProduct_sub] at e
  exact e

def lean (m:ι→ℝ) (u:Row ι ℝ) (o i:ι) (Z:V ℝ) :=
  Skiff.slope (m o+m i) Z (field m u o Z)/lead (m o+m i)

structure Stage (m:ι→ℝ) (u:Row ι ℝ) (q v:ℝ→Row ι ℝ) (o i j k:ι)
    (Z W N:V ℝ) (J U₀ r:ℝ):Prop where
  view:Site (trunk m u o j q v Z W N) (trunk m u o k q v Z W N)
    (inner m u o i q v Z W N) (stamp m u o j Z W) (stamp m u o k Z W) J U₀ r
    (lean m u o i Z) (share m o i) (share m i o) (m o+m i) (breadth (Harbor.edge q o i))
  fan:Stern.Fan (m o+m i) (len (u k-u j)) J U₀ r
    (stamp m u o j Z W) (stamp m u o k Z W)

lemma stage (g:Quad u o i j k) (p:Study m I q v u)
    (w:StudyView m u o i q v Z W N (field m u o Z))
    (y:Photo Z W N (u j-u o) (u k-u o))
    (l:Stern.Stretch J U₀ r (stamp m u o j Z W))
    (d:Stern.Stretch J U₀ r (stamp m u o k Z W)) :
    Stage m u q v o i j k Z W N J U₀ r:=by
  let X₁:=trunk m u o j q v Z W N
  let X₂:=trunk m u o k q v Z W N
  have chart : Quay.Chart X₁ X₂ (stamp m u o j Z W) (stamp m u o k Z W) J U₀ r :=
    ⟨column_read p o j Z W N,column_read p o k Z W N,l,d,y.base⟩
  have v₁ : Quay.Frame X₁ X₂ :=
    ⟨column_drive (p.toExterior.group_arc o j) _ _ _,
      column_drive (p.toExterior.group_arc o k) _ _ _,chart.valid⟩
  have n:=g.plane y.one y.two
  have z:=g.swap.influence m Z W
  rw [len_sub (u j) (u k)] at z
  have a:=len_pos y.end_ne
  rw [sub_sub_sub_cancel_right] at a
  have join:=physical p w g rfl rfl v₁
  have l₁:=assembled g p w n l d
  have h₁:=source_safe g p w n
  have h₂:=source_safe g.swap p w n
  refine ⟨⟨⟨chart,join,l₁,clear_tilt w,Reed.exact_slope w⟩,h₁,h₂,solid_ne w,?_,
      tide_triple g p w n,support g p w n,support g.swap p w n⟩,
      chart.fan join l₁ h₁ h₂ (add_pos (p.run.mass o) (p.run.mass i))
        a (g.influence m Z W) z⟩
  exact cube_gain (lead_pos w.mass) (((Clear.pair_unit w).start.pow 3).unique w.toBinary.stretch)

end Cove
