module

public import ThreeBody.SpatialImpact
public import ThreeBody.DropUnique
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! # The distant body has a velocity and a Newtonian acceleration at contact -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

lemma removable {f g : ℝ → E} (hf : ContinuousAt f t) (hg : ContinuousAt g t)
    (hd : ∀ᶠ s in 𝓝[≠] t, HasDerivAt f (g s) s) : HasDerivAt f (g t) t := by
  let D := {s | HasDerivAt f (g s) s}
  have hh : DifferentiableOn ℝ f D := fun _ h =>
    (show HasDerivAt f _ _ from h).differentiableAt.differentiableWithinAt
  have hl : Tendsto (fun s => deriv f s) (𝓝[≠] t) (𝓝 (g t)) :=
    hg.continuousWithinAt.tendsto.congr' (hd.mono fun _ hs => hs.deriv.symm)
  have hr := hasDerivWithinAt_Ici_of_tendsto_deriv hh hf.continuousWithinAt
    (hd.filter_mono (nhdsGT_le_nhdsNE t)) (hl.mono_left (nhdsGT_le_nhdsNE t))
  have hℓ := hasDerivWithinAt_Iic_of_tendsto_deriv hh hf.continuousWithinAt
    (hd.filter_mono (nhdsLT_le_nhdsNE t)) (hl.mono_left (nhdsLT_le_nhdsNE t))
  exact (hℓ.union hr).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)

lemma gap_norms (H : Valid M e p) :
    ‖(pos M p).2.1-(pos M p).1‖ = r₁ p ∧ ‖(pos M p).2.2-(pos M p).2.1‖ = r₂ p ∧
      ‖(pos M p).2.2-(pos M p).1‖ = r₃ p := by
  have a := H.edges.1
  have b := H.edges.2.1
  unfold leftGap at a
  unfold rightGap at b
  rw [a,b,H.back,norm_neg,Q_norm,Q_norm,Q_norm]
  exact ⟨rfl,rfl,rfl⟩

namespace Run
variable (H : Run M e z)
include H

lemma orbit_cont (ht : t ∈ lifetime M e z) : ContinuousAt (orbit M e z) t :=
  (H.place_cont ht).congr (H.near ht).symm

lemma spectator {i : Bodies E → E}
    (h : ∀ (f : ℝ → Bodies E) (v : Bodies E) (t : ℝ), HasDerivAt f v t →
      HasDerivAt (fun u => i (f u)) (i v) t)
    (hi : Continuous i) (hv : ContinuousAt (fun p => i (vel M p)) (z t))
    (ha : ContinuousAt (fun q => i (M.accel q)) (pos M (z t))) :
    HasDerivAt (fun u => i (orbit M e z u)) (i (vel M (z t))) (clock M e z t) ∧
      HasDerivAt (fun u => i (speed M e z u)) (i (M.accel (pos M (z t)))) (clock M e z t) := by
  have ht : clock M e z t ∈ lifetime M e z := ⟨t,rfl⟩
  have hd : ∀ᶠ u in 𝓝[≠] (clock M e z t), u ∈ lifetime M e z ∧
      Sundman.ordinary (orbit M e z u) :=
    (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds (H.live_open.mem_nhds ht))).and
      (H.physical_clear ht)
  have hi' := H.inverse_cont ht
  have hc : ContinuousAt (fun u => i (speed M e z u)) (clock M e z t) := by
    rw [←H.back t] at hv
    exact (hv.comp H.full.cont.continuousAt).comp hi'
  rw [← (H.sync t).2,←H.point t]
  refine ⟨removable (g := fun u => i (speed M e z u))
    (hi.continuousAt.comp (H.orbit_cont ht)) hc ?_,
    removable (g := fun u => i (M.accel (orbit M e z u))) hc ?_ ?_⟩
  · exact hd.mono fun _ hu => h _ _ _ (H.acts hu.1 hu.2).1
  · rw [← H.point t] at ha
    exact ha.comp (H.orbit_cont ht)
  exact hd.mono fun _ hu => h _ _ _ (H.acts hu.1 hu.2).2

end Run

end ThreeBody.Space
