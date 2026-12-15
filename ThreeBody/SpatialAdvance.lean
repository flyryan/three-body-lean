module

public import ThreeBody.SpatialAdvanceDependence
public import ThreeBody.SpatialAdvanceRate

/-! # Continuous phase and clock at any finite forward parameter -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Advance

def follow (M : Masses) (e : ℝ) (z : ℝ → Phase) (s : ℝ) : State := (e,z s,clock M e z s)

lemma solves (H : Run M e z) : Trajectory (augmented M) (follow M e z) :=
  fun t => (hasDerivAt_const t e).prodMk (((H.full t).2).prodMk (H.clock_deriv t))

end Advance

/-- At each finite nonnegative regularized parameter, both the phase and the
physical clock vary continuously with the initial data. This includes binary
contacts. No continuity of the input family at other parameters is required. -/
lemma advance_cont {M : Masses} {e : ℝ → ℝ} {z : ℝ → ℝ → Phase} {u : ℝ}
    (h : ∀ᶠ a in 𝓝 u, Run M (e a) (z a)) (he : ContinuousAt e u)
    (hz : ContinuousAt (fun a => z a 0) u) (s : ℝ) (hs : 0 ≤ s) :
    ContinuousAt (fun a => z a s) u ∧ ContinuousAt (fun a => clock M (e a) (z a) s) u := by
  have ht : ∀ᶠ a in 𝓝 u, Advance.Trajectory (Advance.augmented M)
      (Advance.follow M (e a) (z a)) := h.mono fun _ ha => Advance.solves ha
  have hi : ContinuousAt (fun a => Advance.follow M (e a) (z a) 0) u := by
    simp only [Advance.follow,clock_zero]
    exact he.prodMk_nhds (hz.prodMk_nhds continuousAt_const)
  have hh := Advance.dependence (w:=fun a => Advance.follow M (e a) (z a))
    Advance.domain_open (fun _ hx => Advance.smooth M hx) ht (fun t => (h.self_of_nhds.full t).1) hi hs
  exact ⟨hh.snd.fst,hh.snd.snd⟩

end ThreeBody.Space
