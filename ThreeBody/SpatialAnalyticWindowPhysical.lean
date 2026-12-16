module

public import ThreeBody.SpatialAnalyticWindowRebase
public import ThreeBody.SpatialAnalyticWindowCommon

/-! # An open family realized at every sufficiently early prescribed date -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)


namespace Window
open scoped ENNReal NNReal
open Parameters
variable {a₀ : Params} {U₀ : Set Params} {C₀ : ℝ} {ρ : ℝ≥0}

/-- A global realization with a bounded series can be restarted strictly
before the observed collision, with no intervening contact. -/
lemma earlier {X : Trial t} (h : Parameters.First U₀ G X)
    (hb : Bounded (Parameters.signal X) ρ C₀) (hs : 0<s) (hr : s<(ρ:ℝ)^3) :
    ∃ Y : Trial s, Parameters.First U₀ G Y ∧ Parameters.signal Y=Parameters.signal X := by
  obtain ⟨hG,hl,_,hx,hp,_,a,ha,he⟩ := h
  have ho : ∀ v ∈ Ico (t-s) t, Sundman.ordinary (X.path v) := by
    rintro v ⟨hv,ht⟩
    exact isolation X.valid X.inside hb (by rw [hl];exact mem_univ _) ht.ne
      (by rw [abs_of_neg (sub_neg.mpr ht)]; linarith)
  obtain ⟨Y,hm,hl',hy,_,heq,_,hf,hh⟩ := rebase hl hx hs ho
  exact ⟨Y,⟨by rwa [hm],hl',hs,hy,by rwa [heq],hf,a,ha,hh.trans he⟩,hh⟩

def Realizes (W : Set Params) (G t : ℝ) : Prop :=
  ∀ x∈W, ∃ X : Trial t, Parameters.First W G X ∧ Parameters.signal X=record (Parameters.data x)

/-- Every open parameter region contains an open subregion whose
members can all be observed on a common interval of dates. That interval
also works for every prescribed positive gravitational constant. -/
theorem physical (ho : IsOpen U₀) (hu : U₀.Nonempty) (hd : U₀⊆domain) :
    ∃ W : Set Params, IsOpen W ∧ W.Nonempty ∧ W⊆U₀ ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ G : ℝ, 0<G → Realizes W G t := by
  have ha : ∀ x∈U₀, ∃ p : ℝ → ℝ, AnalyticAt ℝ p 0 ∧ record (Parameters.data x)=term p := by
    intro a h
    obtain ⟨s,X,_,he⟩ := (Parameters.launch h hd (one_pos : (0:ℝ)<1)).exists
    exact ⟨_,analytic_chart X.valid (regular_launch X.valid) X.inside,he.symm⟩
  obtain ⟨W,hw,hne,hs,ρ,C,hρ,hb⟩ := common (fun a => record (Parameters.data a)) ho hu
    (fun n => (Parameters.reading n).continuous.continuousOn) ha
  refine ⟨W,hw,hne,hs,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (pow_pos (NNReal.coe_pos.mpr hρ) 3)] with t ht
  intro G hG a ha
  obtain ⟨u,X,hx,he⟩ := (Parameters.launch ha (hs.trans hd) hG).exists
  have hu : Bounded (Parameters.signal X) ρ C := by rw [he]; exact hb _ ha
  obtain ⟨Y,hy,hy'⟩ := earlier hx hu ht.1 ht.2
  exact ⟨Y,hy,hy'.trans he⟩

end Window
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
