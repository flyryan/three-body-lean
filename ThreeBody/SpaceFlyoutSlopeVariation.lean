module

public import ThreeBody.SpaceFlyoutSlopeAdverse

/-! # A scalar estimate for the remaining variation of a vector -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Shooting
open BoundedPair (Tail Outcome lengthAt clearance Opening angularCost)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open RadialPhase (Leg Frequency Clock lenz vector reaction response pairing)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
namespace Inclined
open BoundedPair (binding binding_pos)
open Flyout (left right)
open Tilt (base normal axis base_norm normal_norm axis_norm oblique)
variable {p q : ℝ} {K H W : E} {ξ : ℂ} {τ : ℂ → E} {F : ℂ → ℝ}

variable {m : ℝ → E} {P₀ : ℝ → ℝ}

/-- An integrated cone comparison. An adverse derivative is permitted
on any number of subintervals. -/
lemma cone_estimate (ht : t ≤ s)
    (h : ∀ u ≥ t, ∃ (w : E) (b : ℝ), HasDerivAt m w u ∧ HasDerivAt P₀ b u ∧
      ‖w‖ ≤ 2*w 2 - b) :
    ‖m s - m t‖ ≤ (P₀ t - 2*m t 2) - (P₀ s - 2*m s 2) := by
  refine displacement (m:=m) (g₀:=fun u => P₀ u - 2*m u 2) ht ?_
  intro u hu
  obtain ⟨w,b,hw,hb,he⟩ := h u hu.1
  have hx : HasDerivAt (fun u => m u 2) (w 2) u :=
    (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 2).hasFDerivAt.comp_hasDerivAt _ hw
  exact ⟨_,_,hw,hb.sub (hx.const_mul 2),by linarith only [he]⟩

lemma cone_to_infinity
    (hi : Tendsto m atTop (𝓝 0)) (hp : ∀ u ≥ t, 0 ≤ P₀ u)
    (h : ∀ u ≥ t, ∃ (w : E) (b : ℝ), HasDerivAt m w u ∧ HasDerivAt P₀ b u ∧
      ‖w‖ ≤ 2*w 2 - b) (hs : t ≤ s) : ‖m s‖ ≤ P₀ t - 2*m t 2 := by
  have hl : Tendsto (fun u => m u 2) atTop (𝓝 0) :=
    ((proj_cont 2).tendsto (0:E)).comp hi
  have hh := (hi.sub_const (m s)).norm.sub (hl.const_mul 2)
  rw [zero_sub,norm_neg,mul_zero,sub_zero] at hh
  apply le_of_tendsto hh
  filter_upwards [eventually_ge_atTop s] with u hu
  have hx := cone_estimate hu (fun r hr => h r (hs.trans hr))
  have hy := cone_estimate hs h
  linarith only [hx,hy,norm_nonneg (m s - m t),hp _ (hs.trans hu)]

/-- A nonzero future excursion requires a negative component now. -/
theorem cone_strict (hi : Tendsto m atTop (𝓝 0))
    (hc : ∃ c, ∀ s ≥ t, ‖m s‖ ≤ c)
    (hd : ∀ K : ℝ, 0 ≤ K → (∀ s ≥ t, ‖m s‖ ≤ K) →
      ∃ P₀ : ℝ → ℝ, P₀ t ≤ K/1000 ∧ (∀ u ≥ t, 0 ≤ P₀ u) ∧
        ∀ u ≥ t, ∃ (w : E) (b : ℝ), HasDerivAt m w u ∧ HasDerivAt P₀ b u ∧
          ‖w‖ ≤ 2*w 2 - b)
    (hx : ∃ s ≥ t, m s ≠ 0) :
    m t 2 < 0 ∧ ∀ s ≥ t, 999/1000*‖m s‖ ≤ -2*m t 2 := by
  let I := (fun s => ‖m s‖) '' Ici t
  let K := sSup I
  have hn : I.Nonempty := ⟨_,t,le_rfl,rfl⟩
  obtain ⟨c,hc⟩ := hc
  have hb : BddAbove I := by
    refine ⟨c,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact hc u hu
  have bound (s : ℝ) (hs : t ≤ s) : ‖m s‖ ≤ K :=
    le_csSup hb (show ‖m s‖ ∈ I from ⟨s,hs,rfl⟩)
  obtain ⟨s,hs,hh⟩ := hx
  have hk := (norm_pos_iff.mpr hh).trans_le (bound s hs)
  obtain ⟨P₀,hp,hq,he⟩ := hd K hk.le bound
  have hv : K ≤ P₀ t - 2*m t 2 := by
    apply csSup_le hn
    rintro _ ⟨u,hu,rfl⟩
    exact cone_to_infinity hi hq he hu
  exact ⟨by linarith only [hk,hv,hp],fun r hr => by linarith only [bound r hr,hv,hp]⟩

end Inclined

end Shooting
end Tidal

end ThreeBody.Space
