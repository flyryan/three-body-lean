module

public import ThreeBody.SpatialScaleCatalogue

/-! # One clock time simultaneously for all rational initial data -/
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
open Sides
open scoped RealInnerProductSpace
namespace QuotientTest

instance : Countable Launch :=
  Function.Injective.countable
    (f:=fun x : Launch => (x.weights,x.gravity,x.sites,x.rates))
    (by rintro ⟨a,b,c,d⟩ ⟨w,x,y,z⟩;simp)

def legal := {X : Launch // X.valid}

instance : Countable legal := by unfold legal; infer_instance

lemma pick (x : legal) :
    ∃ D f, MaximalFlight (x.1.physical x.2) x.1.position x.1.velocity D f :=
  spatial _ _ _ (Launch.ordinary x.2)

def entry (x : legal) : Entry :=
  ⟨x.1.physical x.2,x.1.position,x.1.velocity,(pick x).choose,
    (pick x).choose_spec.choose,Launch.ordinary x.2,(pick x).choose_spec.choose_spec⟩

variable {X Y : Launch}

lemma agree_with (hx : X.valid)
    (H : MaximalFlight (X.physical hx) X.position X.velocity D f) :
    (entry ⟨X,hx⟩).domain = D ∧ EqOn (entry ⟨X,hx⟩).readAt (inertiaAt (X.physical hx) f) D := by
  obtain ⟨hd,he⟩ := H.unique (entry ⟨X,hx⟩).maximal
  refine ⟨hd.symm,fun u hu => ?_⟩
  exact congrArg (X.physical hx).spread (he hu).symm

/-- One exceptional set works for every rational input pair, every
choice of maximal solutions and every identifiable first entry. -/
theorem simultaneous :
    ∃ A : Set ℝ, A.Countable ∧ Dense Aᶜ ∧
    ∀ t ∉ A, ∀ {X Y : Launch} (hx : X.valid) (hy : Y.valid)
      {D F : Set ℝ} {f g : ℝ → Triple3},
      MaximalFlight (X.physical hx) X.position X.velocity D f →
      MaximalFlight (Y.physical hy) Y.position Y.velocity F g →
      Identified (X.physical hx) X.position X.velocity D f →
      t ∈ D ∩ F →
      (inertiaAt (X.physical hx) f t=inertiaAt (Y.physical hy) g t ↔ run X Y=.equivalent) := by
  obtain ⟨A,ha,hd,hc⟩ := catalogue entry
  refine ⟨A,ha,hd,?_⟩
  intro t ht X Y hx hy D F f g H K hi hm
  obtain ⟨hdx,he⟩ := agree_with hx H
  obtain ⟨hdy,hf⟩ := agree_with hy K
  refine ⟨fun heq => (complete_on hx hy H K hi).mpr ?_,fun hr => (sound hx hy H K hr).size hm.1⟩
  have hh := (hc t ht ⟨X,hx⟩ ⟨Y,hy⟩ (by rw [hdx,hdy];exact hm)).mp
    ((he hm.1).trans (heq.trans (hf hm.2).symm))
  apply Signal.from_samples H K (Launch.ordinary hx) (Launch.ordinary hy) hm
  apply Eventually.frequently
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    ((H.flight.isOpen.inter K.flight.isOpen).mem_nhds hm)] with u hu
  exact (he hu.1).symm.trans ((hh.size (hdx.symm ▸ hu.1)).trans (hf hu.2))

end QuotientTest

end ThreeBody.Space.Tidal.LongRange.Impact
