module

public import Cove.Bridge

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
theorem indices (g:Quad u o i j k) (p:Study m I q v u):
    ∃ Z,Binary (m o+m i) (Harbor.edge q o i) (Harbor.edge v o i) Z (field m u o Z) ∧
      Compatible m u Z ∧ Twin (u j-u o) (u k-u o) Z (m o) (m i) (m j) (m k) ∧
      Z ⨯₃ field m u o Z=0:=by
  obtain ⟨Z,b,h,_,s⟩:=Reed.indices g p
  obtain ⟨W,N,r⟩:=photograph g.apex (h o j k g.apex).1 b.unit
  exact ⟨Z,b,h,reflect p.run.mass (proportions g p (orient g p b r.toView) r h) r,s⟩

variable [DecidableEq ι] {G : ℝ}
    (hG : 0<G) (hm : ∀ i, 0<m i)
    (op : IsOpen I) (conn : IsPreconnected I) (apart : ∀ t ∈ I, Four.Apart (q t))
    (dq : ∀ t ∈ I, HasDerivAt q (v t) t)
    (dv : ∀ t ∈ I, ∀ i, HasDerivAt (fun u => v u i)
      (∑ j ∈ Finset.univ.erase i, ((G*m j) / (√((q t j-q t i) ⬝ᵥ (q t j-q t i)))^3)
        • (q t j - q t i)) t)
    (late : ∀ᶠ t in atTop,t∈I)
    (limit : Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 u))
    (oi:o≠i) (same:u i=u o)
    (all : ∀ l,l=o ∨ l=i ∨ l=j ∨ l=k)
    (tri : (u j-u o) ⨯₃ (u k-u o)≠0)
    (planar : ∀ᶠ t in atTop, flat (q t))
include hG hm op conn apart dq dv late limit oi same all tri planar



/-- Each single has the same mass as the other. At infinity the two
single velocity differences are related by a half-turn about the pair
direction, or by reflection in the perpendicular plane. In the latter
case the two masses in the pair also agree. -/
theorem moving_plane (rotates : ¬Four.Plane I q) :
    ∃ Z,Binary (G*m o+G*m i) (Harbor.edge q o i) (Harbor.edge v o i) Z
      (field (fun l=>G*m l) u o Z) ∧ Twin (u j-u o) (u k-u o) Z (m o) (m i) (m j) (m k) ∧
      Z ⨯₃ field (fun l=>G*m l) u o Z=0 ∧ Reed.Straight (Harbor.edge q o i) (Harbor.edge v o i) Z:=by
  have g:Quad u o i j k:=⟨oi,same,all,tri⟩
  have p:Study (fun l=>G*m l) I q v u :=
    ⟨⟨Four.newton hG hm op conn apart dq dv,late,limit⟩,g.small,⟨o,j,k,tri⟩,planar,rotates⟩
  obtain ⟨Z,b,_,⟨s,h⟩,n⟩:=indices g p
  exact ⟨Z,b,⟨mul_left_cancel₀ hG.ne' s,h.imp_right fun a=>⟨mul_left_cancel₀ hG.ne' a.1,a.2⟩⟩,
    n,Reed.straight b.toCompass n⟩

theorem unequal (h:m j≠m k) : Four.Plane I q:=by
  by_contra e
  obtain ⟨_,_,d,_⟩:=moving_plane hG hm op conn apart dq dv late limit oi same all tri planar e
  exact h d.1

end Cove
