module

public import ThreeBody.SpaceFlyoutCoulombSixth

/-! # Repeated contacts impose a condition on the exterior intercept -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
/-- Contacts of the pair at arbitrarily large physical times. -/
def Contacts (f : ℝ → Triple3) : Prop :=
  ∃ᶠ t in atTop, lengthAt f t = 0

lemma Contacts.excludes (hc : Contacts f)
    (hp : ∀ᶠ t in atTop, 0 < lengthAt f t) : False :=
  hc (hp.mono fun _ ht => ht.ne')

lemma Contacts.singular (hc : Contacts f) (M : Masses) (D : Set ℝ) :
    ¬ Detection.Hyperbolic M D f := by
  rintro ⟨T,b,L,c,h,_⟩
  exact hc.excludes ((eventually_ge_atTop T).mono fun t ht =>
    h.lower.trans_le (h.pairBounds t ht).1)

/-- Directions, time scale, phase and offset for one limiting radial binary. -/
structure Ray (M : Masses) (f : ℝ → Triple3) (ℓ θ : ℝ) (W B d : E) : Prop where
  zero : Tendsto (BoundedPair.turn f) atTop (𝓝 0)
  speed : 0 < ‖W‖
  outer : Tendsto (deriv (jacobi M f)) atTop (𝓝 W)
  offset : Offset M f W B
  positive : 0 < ℓ
  unit : ‖d‖ = 1
  close : RadialPhase.Close (fun t => pair (f t))
      (fun t => RadialPhase.radial (gm M) ℓ θ t • d)

lemma ray (H : Ejection.Journey M e D f) (h : Outcome D f)
    (hs : ¬Detection.Hyperbolic M D f) : ∃ ℓ θ W B d, Ray M f ℓ θ W B d := by
  obtain ⟨ℓ,θ,W,d,_,_,_,hl,hw,hd,hW,_,_,_,hx,_⟩ := RadialPhase.spatial H h hs
  obtain ⟨B,hB,_⟩ := offset H.toFlight h (RadialPhase.repeat_line (gm_pos M) hl hx) hw hW
  exact ⟨ℓ,θ,W,B,d,((h.singular_iff H).mp hs).1,hw,hW,hB,hl,hd,hx⟩

lemma Ray.sixth (g : Ray M f ℓ θ W B d) (H : Ejection.Journey M e D f)
    (h : Outcome D f) (hn : ¬Average.Oblique W d) :
    Sixth M f (gm M/ℓ^2) W B d := by
  obtain ⟨V,hV,_⟩ := LongRange.sixth H h g.zero g.speed g.outer g.positive g.unit g.close hn
  have he : B = V := tendsto_nhds_unique g.offset hV.offset
  exact he.symm ▸ hV

lemma Ray.balanced (g : Ray M f ℓ θ W B d) (H : Ejection.Journey M e D f)
    (h : Outcome D f) (hc : Contacts f) :
    Balanced M (gm M/ℓ^2) W B d := by
  have hn : ¬Average.Oblique W d := fun ho => hc.excludes
    ((Average.sharp H h g.zero g.speed g.outer g.positive g.close).avoids ho
      (div_pos (gm_pos M) (pow_pos g.positive _)) g.speed)
  exact by_contra fun he => hc.excludes ((g.sixth H h hn).avoids he)

theorem necessary (H : Ejection.Journey M e D f) (h : Outcome D f) (hc : Contacts f) :
    ∃ ℓ θ W B d, Ray M f ℓ θ W B d ∧ Balanced M (gm M/ℓ^2) W B d ∧
      Tendsto (fun t => t^3 • BoundedPair.turn f t) atTop (𝓝 0) ∧
      Tendsto (fun t => t^6*lengthAt f t) (minima f) (𝓝 0) := by
  obtain ⟨ℓ,θ,W,B,d,g⟩ := ray H h (hc.singular M D)
  have hb := g.balanced H h hc
  have hn : ¬Average.Oblique W d := by
    rintro ⟨ha,he⟩
    rcases hb with h₁|h₂
    · exact he h₁.1
    exact ha h₂.1
  have hs := g.sixth H h hn
  have hz := (drift_zero M B (div_pos (gm_pos M) (pow_pos g.positive 2))
    g.speed g.unit hn).mpr hb
  refine ⟨ℓ,θ,W,B,d,g,hb,?_,?_⟩
  · simpa only [hz] using hs.spin
  simpa [depth₆,hz] using hs.closest

end Tidal.LongRange

end ThreeBody.Space
