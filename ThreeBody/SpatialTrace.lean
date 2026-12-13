module

public import ThreeBody.SpatialJoin

/-! # Every physical motion comes from a single lifted solution -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

structure Motion (M : Masses) (e : ℝ) (D : Set ℝ) (f g : ℝ → Triple3) : Prop where
  isOpen : IsOpen D
  interval : IsPreconnected D
  origin : 0 ∈ D
  law : ∀ t ∈ D, Law M e f g t

theorem Run.motion (H : Run M e z) :
    Motion M e (lifetime M e z) (orbit M e z) (speed M e z) :=
  ⟨H.live_open,H.live_interval.isPreconnected,at_zero _ _ _,fun _ ht => H.law ht⟩

lemma Run.common (H : Run M e z) (W : Run M e w) (G : Law M e f g t)
    (hz : record M e z a =ᶠ[𝓝 t] f) (hw : record M e w b =ᶠ[𝓝 t] f) :
    record M e z a = record M e w b := by
  have hn := eventually_eventually_nhds.mpr hz
  have hn' := eventually_eventually_nhds.mpr hw
  obtain ⟨s,hs,h,h'⟩ := (G.isolated.and
    ((hn.and hn').filter_mono nhdsWithin_le_nhds)).exists
  replace h : record M e z a =ᶠ[𝓝 s] f := h
  replace h' : record M e w b =ᶠ[𝓝 s] f := h'
  have hc : Sundman.ordinary (record M e z a s) := by rwa [h.eq_of_nhds]
  have hc' : Sundman.ordinary (record M e w b s) := by rwa [h'.eq_of_nhds]
  have he := h.trans h'.symm
  exact H.coincide W hc he.eq_of_nhds
    ((he.hasDerivAt_iff.mp (H.record_acts hc).1).unique (W.record_acts hc').1)

namespace Motion
variable (A : Motion M e D f g)
include A

lemma patch (ht : t ∈ D) : ∃ z, Run M e z ∧ record M e z t =ᶠ[𝓝 t] f :=
  (A.law t ht).patch (eventually_of_mem (A.isOpen.mem_nhds ht) A.law)

lemma local_iff (H : Run M e z) (a : ℝ) (ht : t ∈ D) :
    ∀ᶠ s in 𝓝[D] t, record M e z a =ᶠ[𝓝 t] f ↔ record M e z a =ᶠ[𝓝 s] f := by
  obtain ⟨w,W,hw⟩ := A.patch ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (eventually_eventually_nhds.mpr hw)] with s hs h
  constructor
  · intro h₀
    rw [H.common W (A.law _ ht) h₀ hw]
    exact h
  intro h₀
  rw [H.common W (A.law _ hs) h₀ h]
  exact hw

theorem represented : ∃ z, Run M e z ∧ D ⊆ lifetime M e z ∧
    (∀ t ∈ D, orbit M e z =ᶠ[𝓝 t] f) ∧
    ∀ t ∈ D, Sundman.ordinary (f t) → speed M e z t = g t := by
  obtain ⟨z,H,hz⟩ := A.patch A.origin
  have h (t : ℝ) (ht : t ∈ D) : orbit M e z =ᶠ[𝓝 t] f := by
    have hh := A.interval.induction₂ (fun s u => record M e z 0 =ᶠ[𝓝 s] f ↔
      record M e z 0 =ᶠ[𝓝 u] f) (fun _ hu => A.local_iff H 0 hu)
      (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) A.origin ht
    have he : record M e z 0 = orbit M e z := by funext u; rw [record,sub_zero]
    rw [←he]
    exact hh.mp hz
  have hi : D ⊆ lifetime M e z := by
    intro t ht
    rw [H.domain_test,(h t ht).eq_of_nhds]
    exact (A.law _ ht).apart
  refine ⟨z,H,hi,h,?_⟩
  intro t ht hc
  have hd := (A.law _ ht).regular hc
  have hc' : Sundman.ordinary (orbit M e z t) := by rwa [(h t ht).eq_of_nhds]
  exact ((h t ht).hasDerivAt_iff.mp (H.acts (hi ht) hc').1).unique hd.2.2.1

end Motion

end ThreeBody.Space
