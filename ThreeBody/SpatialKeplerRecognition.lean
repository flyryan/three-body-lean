module

public import ThreeBody.SpatialKeplerResolution
public import ThreeBody.SpatialKeplerResult

/-! # Recognizing a unique periodic asymptote from rational launch data -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Scattering
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R : ℝ} {n i : ℕ}

open Enclosures

/-- On a complete future ray the relative escape velocity tends to a
nonzero vector and the pair approaches a periodic solution in position.
No rates are part of the definition. -/
def KeplerEscape (M : Masses) (D : Set ℝ) (f : ℝ → Triple3) : Prop :=
  (∀ᶠ t in atTop, t ∈ D) ∧
  (∃ U : E, 0 < ‖U‖ ∧ Tendsto (fun t => Flyout.offset M (deriv f t)) atTop (𝓝 U)) ∧
  (∃ X Y, Asymptote M f X Y)

lemma KeplerEscape.hyperbolic (h : KeplerEscape M D f) :
    Detection.Hyperbolic M D f := by
  obtain ⟨hd,⟨U,hu,hv⟩,X,Y,⟨T,ht⟩,hx⟩ := h
  obtain ⟨c,hc,hr⟩ := linear_escape hu hv
  obtain ⟨a,b,ha,hb⟩ := ht.annulus hx
  obtain ⟨s,hs⟩ := eventually_atTop.mp (hd.and (hb.and hr))
  exact ⟨s,a,b,c,⟨ha,fun _ h => (hs _ h).1,fun t h => (hs t h).2.1⟩,hc,
    fun t h => (hs t h).2.2⟩

/-- The stronger rates hold for the same motion. -/
def Quantified (M : Masses) (D : Set ℝ) (f : ℝ → Triple3) : Prop :=
  (∀ᶠ t in atTop, t ∈ D) ∧
  (∃ U : E, 0 < ‖U‖ ∧ Tracks 1 (fun t => Flyout.offset M (deriv f t)) (fun _ => U)) ∧
  (∃ K : ℝ, ∃ l : Ellipse, Resolved M f K l) ∧
  (∃! Z : (ℝ → E) × (ℝ → E), Asymptote M f Z.1 Z.2)

theorem quantified (H : MaximalFlight M Q V D f) (h : Detection.Hyperbolic M D f) :
    Quantified M D f := by
  obtain ⟨a⟩ := from_detection H h
  obtain ⟨U,hu,hv⟩ := a.escape_velocity
  exact ⟨((Detection.eventual_iff H).mp h).mono fun _ ht => ht.1,
    ⟨U,a.bounds.pace.trans_le hu,hv⟩,a.resolve,a.unique⟩

lemma Quantified.escape (h : Quantified M D f) : KeplerEscape M D f := by
  obtain ⟨hd,⟨U,hu,hv⟩,⟨K,l,hl⟩,_⟩ := h
  exact ⟨hd,⟨U,hu,hv.limit (by decide)⟩,_,_,hl.matching⟩

theorem kepler_iff (H : MaximalFlight M Q V D f) :
    Detection.Hyperbolic M D f ↔ KeplerEscape M D f :=
  ⟨fun h => (quantified H h).escape,KeplerEscape.hyperbolic⟩

theorem kepler_search (p : Problem) :
    (∃ n, Detect.step p n = true) ↔ ∃ hp : p.Valid, ∃ D f,
      p.Flight hp D f ∧ KeplerEscape (p.system hp).physical D f := by
  rw [Detect.escape_search]
  exact ⟨fun ⟨hp,D,f,H,h⟩ => ⟨hp,D,f,H,(kepler_iff H).mp h⟩,
    fun ⟨hp,D,f,H,h⟩ => ⟨hp,D,f,H,h.hyperbolic⟩⟩

theorem recognized_orbit {p : Problem} (hp : p.Valid) (H : p.Flight hp D f)
    (hs : Detect.search p n = true) : Quantified (p.system hp).physical D f := by
  obtain ⟨_,he⟩ := Detect.search_sound hs
  exact quantified H (he D f H)

theorem example_orbit :
    let p := initialCase 9 5 1
    ∃ hp : p.Valid, ∃ D f, p.Flight hp D f ∧ Quantified (p.system hp).physical D f := by
  obtain ⟨hp,D,f,H,_,hm⟩ := first_flight
  exact ⟨hp,D,f,H,quantified H hm⟩

end Tidal.Scattering

end ThreeBody.Space
