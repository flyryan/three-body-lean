module

public import LinePivot.Rescale

@[expose] public section
namespace LineChart
noncomputable section
open scoped Matrix Classical
open Four LineGuard LineBasis LineArea Finset 

namespace Frame

variable {F : Frame} {μ : List4 ℝ} {l a β δ t p g : ℝ}

def Pivot (F : Frame) (x : ℝ) : Prop :=
  ∃ (m : ℝ) (q : F.Good x m), ∀ n, test q.pivot n=0

/-- Reduction from the physical coefficient data. There is no
integrality premise on the direction or on the multiplier. -/
theorem pivot_transfer (regular : F.Regular)
    (pos : ∀ i,0<μ i) (b : Balanced μ F.u F.v l)
    (f : Family μ F.u F.v l a β δ t p g) (e : 4*β^2=1)
    (z : LineBasis.angle μ F.u F.v (t/δ)≠0) : F.Pivot (t/δ) := by
  have d:=unit_spoke F.first F.last (pos 3) b f e
  obtain ⟨k,k₀,r,s⟩:=F.proportional regular b (t:=t/δ) (first_mode f b e d)
    (b.positive pos F.first F.last).ne'
  subst μ l
  have w : ∀ j,F.N (t/δ) j≠0 := by
    intro j u
    exact (pos j).ne' (by rw [Pi.smul_apply,smul_eq_mul,u,mul_zero])
  have ds:=F.defined (t/δ) w
  have cs:=F.amplitude (t/δ) k ds z
  have q : F.Good (t/δ) ((1/(β*δ)*a)*k) :=
    ⟨ds,cs,mul_ne_zero (mul_ne_zero (div_ne_zero one_ne_zero (LineBasis.normalize e d)) f.scale) k₀⟩
  exact ⟨_,q,q.pivot_vanish f e d⟩

open Strait Tilt Horizon LinePencil Set Filter Beam EqualStep

variable {I : Set ℝ} {Q V : ℝ→Four.Row Label ℝ} {U B₀ : Four.Row Label ℝ}
  {x y z : Tilt.V ℝ} {α γ ν σ : ℝ}

/-- One ordered set of limiting sites. The shorter outer gap comes
first. A coplanar escape in this frame at half shear gives a common
zero of all the bounded-degree tests. -/
theorem pivot_physical (regular : F.Regular) (d : 2≤F.v-F.u)
    (n : ¬LineCensus.PairedOrder μ)
    (hc : Central μ I Q V U B₀ ν) (flat : ∀ᶠ r in atTop,leanOn (Q r))
    (fr : Oblique U B₀ x y z σ α β γ F.u F.v)
    (h : 4*β^2=1)
    (eq : ∀ i,axis B₀ 0 y i=p*sites F.u F.v i+shape δ t i) : F.Pivot (t/δ) := by
  have b:=fr.eq hc.inward
  have k:=scaled_pos hc.run.mass
  have a₀:=portrait_family hc flat fr eq
  have j:=unit_spoke F.first F.last (k 3) b a₀ h
  exact pivot_transfer regular k b a₀ h
    (outside F.first F.last d n hc flat fr h j eq (first_mode a₀ b h j))

end Frame

end

end LineChart
