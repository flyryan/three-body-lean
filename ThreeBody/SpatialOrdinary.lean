module

public import ThreeBody.SpatialLaw

/-! # Agreement with any ordinary arc, all the way to a possibly singular endpoint -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

def recordState (M : Masses) (e : ℝ) (z : ℝ → Phase) (a t : ℝ) :=
  (record M e z a t,rates M e z a t)

lemma Run.sample_rate (H : Run M e z) (h : Sundman.ordinary (record M e z a t)) :
    HasDerivAt (recordState M e z a) (Release.field M (recordState M e z a t)) t :=
  (H.record_acts h).1.prodMk (H.record_acts h).2

def OrdinaryArc (M : Masses) (e : ℝ) (f g : ℝ → Triple3) (D : Set ℝ) : Prop :=
  ∀ t ∈ D, Law M e f g t ∧ Sundman.ordinary (f t)

namespace OrdinaryArc
variable (h : OrdinaryArc M e f g D) (ho : IsOpen D)
include h ho

lemma near_match (H : Run M e z) (ht : t ∈ D) (hh : (f t,g t) = recordState M e z a t) :
    ∀ᶠ u in 𝓝 t, (f u,g u) = recordState M e z a u := by
  have hc : Sundman.ordinary (record M e z a t) := by
    rw [← (show f t = record M e z a t from congrArg Prod.fst hh)]
    exact (h t ht).2
  obtain ⟨l,r,ht',hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (ho.mem_nhds ht) (show {u | Sundman.ordinary (record M e z a u)} ∈ 𝓝 t from
      Sundman.ordinary_near (H.record_cont a).continuousAt hc))
  have hf := unique_phase (f := fun s => (f s,g s)) (g := recordState M e z a)
    (v := Release.field M) ht'
    (fun s hs => Release.field_regular M (h s (hr hs).1).2)
    (fun s hs => (h s (hr hs).1).1.phase (h s (hr hs).1).2)
    (fun s hs => H.sample_rate (hr hs).2) hh
  exact eventually_of_mem (Ioo_mem_nhds ht'.1 ht'.2) fun _ hu => hf hu

lemma locally (H : Run M e z) (a : ℝ) (ht : t ∈ D) :
    ∀ᶠ u in 𝓝 t, (f t,g t) = recordState M e z a t ↔ (f u,g u) = recordState M e z a u := by
  by_cases hh : (f t,g t) = recordState M e z a t
  · exact (h.near_match ho H ht hh).mono (fun _ hx => iff_of_true hh hx)
  by_cases hx : f t = record M e z a t
  · have hc := (h t ht).2
    have hv : Sundman.ordinary (record M e z a t) := hx ▸ hc
    have hd := ((h t ht).1.phase hc).continuousAt.sub (H.sample_rate hv).continuousAt
    exact (hd.eventually_ne (sub_ne_zero.mpr hh)).mono
      (fun _ hs => iff_of_false hh (sub_ne_zero.mp hs))
  have hn := ((h t ht).1.cont.sub (H.record_cont a).continuousAt).eventually_ne
    (sub_ne_zero.mpr hx)
  filter_upwards [hn] with u hu
  exact iff_of_false hh (fun he => sub_ne_zero.mp hu (congrArg Prod.fst he))

theorem represented (hd : IsPreconnected D) (ht : t ∈ D) :
    ∃ z, Run M e z ∧ EqOn (record M e z t) f D := by
  obtain ⟨z,H,hx,hv⟩ := (h t ht).1.seed (h t ht).2
  let P (u : ℝ) := (f u,g u) = recordState M e z t u
  have hp : P t := Prod.ext hx.symm hv.symm
  refine ⟨z,H,?_⟩
  intro u hu
  have hh := hd.induction₂ (fun s u => P s ↔ P u)
    (fun _ hs => (h.locally ho H t hs).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) ht hu
  exact congrArg Prod.fst (hh.mp hp).symm

end OrdinaryArc

end ThreeBody.Space
