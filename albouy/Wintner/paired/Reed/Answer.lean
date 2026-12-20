module

public import Reed.Triangle

@[expose] public section
noncomputable section
namespace Reed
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
lemma aligned (g:Quad u o i j k) (p:Study m I q v u)
    (w:StudyView m u o i q v Z W N (field m u o Z))
    (y:Photo Z W N (u j-u o) (u k-u o))
    (h:Pattern (u j-u o) (u k-u o) (m j) (m k) Z) :
    Z ⨯₃ field m u o Z=0 := by
  have n:N ⬝ᵥ field m u o Z=0:=by
    rw [two_terms g]
    simp only [tidal,dotProduct_sub,dotProduct_add,dotProduct_smul,y.one,y.two,
      y.toView.norm,smul_zero,sub_zero,add_zero]
  have b:=y.toView.horizontal n
  rw [zero g p w y h,zero_smul,add_zero] at b
  rw [b,map_smul,cross_self,smul_zero]

theorem indices (g:Quad u o i j k) (p:Study m I q v u) :
    ∃ Z,Binary (m o+m i) (Harbor.edge q o i) (Harbor.edge v o i) Z (field m u o Z) ∧
      Compatible m u Z ∧ Pattern (u j-u o) (u k-u o) (m j) (m k) Z ∧
      Z ⨯₃ field m u o Z=0 := by
  obtain ⟨Z,b,h,t⟩:=diagram g p
  obtain ⟨W,N,r⟩:=photograph g.apex (h o j k g.apex).1 b.unit
  exact ⟨Z,b,h,t,aligned g p (orient g p b r.toView) r t⟩

variable {m₀:ℝ}
def Straight (z w:ℝ→V ℝ) (Z:V ℝ) : Prop :=
  Tendsto (unit_turn z w) atTop (𝓝 0) ∧
    Tendsto (fun t=>t • (direction z t-Z)) atTop (𝓝 0)

lemma straight (b:Compass m₀ z w Z A) (h:Z ⨯₃ A=0) : Straight z w Z:=by
  constructor
  · simpa only [late_spin,h,smul_zero] using b.impulse
  · simpa only [offset,h,map_zero,smul_zero,LinearMap.zero_apply] using b.bend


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


/-- The limiting relative direction is a tidal eigenline even for an
equilateral limiting triangle. Thus the apparent first-order reorientation
vanishes. -/
theorem moving_plane (rotates : ¬Four.Plane I q) :
    ∃ Z,Binary (G*m o+G*m i) (Harbor.edge q o i) (Harbor.edge v o i) Z
      (field (fun l=>G*m l) u o Z) ∧ Pattern (u j-u o) (u k-u o) (m j) (m k) Z ∧
      Z ⨯₃ field (fun l=>G*m l) u o Z=0 ∧ Straight (Harbor.edge q o i) (Harbor.edge v o i) Z:=by
  have g:Quad u o i j k:=⟨oi,same,all,tri⟩
  have p:Study (fun l=>G*m l) I q v u :=
    ⟨⟨Four.newton hG hm op conn apart dq dv,late,limit⟩,g.small,⟨o,j,k,tri⟩,planar,rotates⟩
  obtain ⟨Z,b,_,⟨s,h⟩,n⟩:=indices g p
  exact ⟨Z,b,⟨s,h.imp_right fun a=>⟨mul_left_cancel₀ hG.ne' a.1,a.2⟩⟩,n,straight b.toCompass n⟩

end Reed
