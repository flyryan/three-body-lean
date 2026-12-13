module

public import ThreeBody.SpaceReadRates

/-! # A new physical initial-value problem based at any regular time -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Reading
open Arithmetic Horizon.Shared
open Enclosures hiding Point
variable {M : Masses} {e s u t : ℝ} {z : ℝ → Phase} {A B I : Sphere}
  {q l r : ℚ} {m n j k : ℕ} {c : Circuit.Plan} {d : Input}
  {v : ℝ → Sphere} {w : Array Point}

/-- This is an ordinary initial state. The shifted orbit inherits the same
binary continuation law and is the unique maximal physical flight. -/
theorem restarted (H : Run M e z) (hall : lifetime M e z = univ)
    (ho : Sundman.ordinary (orbit M e z t)) :
    MaximalFlight M (orbit M e z t) (speed M e z t) univ
      (fun r => orbit M e z (t+r)) := by
  have ht : t ∈ lifetime M e z := hall.symm ▸ mem_univ t
  have hu : lifetime M e (focus M e z t) = univ := by
    ext r
    unfold focus
    rw [H.live_shift,hall]
    exact iff_of_true (mem_univ _) (mem_univ _)
  have hg : path M e (focus M e z t) 0 0 = (fun r => orbit M e z (t+r)) := by
    funext r
    rw [path,H.restart ht]
    simp [shiftBy,diag]
  have hf := (H.focused t).flight 0 0
  rw [hu,hg] at hf
  have hv : HasDerivAt (fun r => orbit M e z (t+r)) (speed M e z t) 0 := by
    have h : HasDerivAt (orbit M e z) (speed M e z t) (t+0) := by
      rw [add_zero]
      exact (H.acts ht ho).1
    exact h.comp_const_add t 0
  obtain ⟨D,f,h⟩ := spatial M _ (speed M e z t) ho
  obtain ⟨he,hh⟩ := h.longest _ _ _ hf (by rw [add_zero]) hv
  have hD := Set.Subset.antisymm (subset_univ D) he
  have hF : f = fun r => orbit M e z (t+r) := funext fun i => hh (mem_univ i)
  rw [←hD,←hF]
  exact h

theorem reappears (H : Run M e z) (hall : lifetime M e z = univ)
    (ho : Sundman.ordinary (orbit M e z t)) {D : Set ℝ} {f : ℝ → Triple3}
    (hf : MaximalFlight M (orbit M e z t) (speed M e z t) D f) :
    D = univ ∧ f (-t) = pos M (z 0) := by
  obtain ⟨hD,hf⟩ := hf.unique (restarted H hall ho)
  refine ⟨hD,?_⟩
  rw [hf (show -t ∈ D by rw [hD]; exact mem_univ _)]
  change orbit M e z (t + -t) = _
  rw [add_neg_cancel]
  exact H.starts.1

end Reading

end ThreeBody.Space
