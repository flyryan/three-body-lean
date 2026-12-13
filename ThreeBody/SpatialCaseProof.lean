module

public import ThreeBody.SpatialCaseData

/-! # A certified change of center for each of the three colliding pairs -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Examples

/-- A physical motion on the entire line together with an exact forecast from
a series whose center is earlier than the contact. -/
structure Witness (M : Masses) (e : ℝ) (p : Phase) (z : ℝ → Phase) : Prop where
  run : Run M e z
  initial : z 0 = p
  forever : lifetime M e z = univ
  motion : Motion M e univ (orbit M e z) (speed M e z)
  isolated : ∀ᶠ t in 𝓝[≠] (0:ℝ), Sundman.ordinary (orbit M e z t)
  earlier : stamp (diskPath M e z (-(1/257))) < 0
  shifted : evaluate (coeffs M e (diskPath M e z (-(1/257)))) (1/257) = pack p 0

lemma from_seed (hv : Valid M e p) (hr : R p = 4) (hs : angular p north east = 1/2) :
    ∃ z, Witness M e p z := by
  obtain ⟨z,⟨hz,H⟩,_⟩ := unique_run (by linarith : 0 < R p) hv
  have ha := H.all_times (s := 0) (x := north) (y := east) (by rw [hz,hs]; norm_num)
  have he := H.returns_to_origin (u := 1/257) (by norm_num)
  rw [hz] at he
  refine ⟨z,H,hz,ha,ha ▸ H.motion,H.physical_clear (at_zero _ _ _),?_,he⟩
  have h := H.globe_strict (a := expanded (width M e) (-(1/257))) (b := 0) (by
    have h := expanded_strict (width_pos M e)
      (show -(1/257:ℝ) ∈ Ioo (-1) 1 by constructor <;> norm_num)
      (show (0:ℝ) ∈ Ioo (-1) 1 by constructor <;> norm_num) (by norm_num)
    simpa only [expanded_zero] using h)
  simp only [H.globe_zero,stamp_packed] at h
  exact h

theorem pair₁ :
    ∃ z, Witness masses₁ (-2) first z ∧
    (orbit masses₁ (-2) z 0).1 = (orbit masses₁ (-2) z 0).2.1 ∧
    Tendsto (fun u => unitEdge ((orbit masses₁ (-2) z u).2.1 - (orbit masses₁ (-2) z u).1))
      (𝓝[≠] (0:ℝ)) (𝓝 arrow) ∧
    Tendsto (fun u => ‖(orbit masses₁ (-2) z u).2.1 - (orbit masses₁ (-2) z u).1‖^3 / u^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (9*(masses₁.G*(masses₁.m₁+masses₁.m₂)/2))) := by
  obtain ⟨z,H⟩ := from_seed (first_valid (-2)) first_size.1 first_spin
  have h : r₁ (z 0) = 0 := by rw [H.initial]; norm_num [r₁,first]
  refine ⟨z,H,?_,?_,?_⟩
  · rw [H.run.starts.1]
    exact (H.run.valid 0).equal₁.mpr h
  · have hd := H.run.direction₁ h
    rw [clock_zero,H.initial] at hd
    rw [←direction]
    exact hd
  simpa only [clock_zero,sub_zero] using H.run.collision₁ h

theorem pair₂ :
    ∃ z, Witness masses₂ 0 second z ∧
    (orbit masses₂ 0 z 0).2.1 = (orbit masses₂ 0 z 0).2.2 ∧
    Tendsto (fun u => unitEdge ((orbit masses₂ 0 z u).2.2 - (orbit masses₂ 0 z u).2.1))
      (𝓝[≠] (0:ℝ)) (𝓝 arrow) ∧
    Tendsto (fun u => ‖(orbit masses₂ 0 z u).2.2 - (orbit masses₂ 0 z u).2.1‖^3 / u^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (9*(masses₂.G*(masses₂.m₂+masses₂.m₃)/2))) := by
  obtain ⟨z,H⟩ := from_seed (second_valid 0) second_size.1 second_spin
  have h : r₂ (z 0) = 0 := by rw [H.initial]; norm_num [r₂,second]
  refine ⟨z,H,?_,?_,?_⟩
  · rw [H.run.starts.1]
    exact (H.run.valid 0).equal₂.mpr h
  · have hd := H.run.direction₂ h
    rw [clock_zero,H.initial] at hd
    rw [←direction]
    exact hd
  simpa only [clock_zero,sub_zero] using H.run.collision₂ h

theorem pair₃ :
    ∃ z, Witness masses₃ 3 third z ∧
    (orbit masses₃ 3 z 0).2.2 = (orbit masses₃ 3 z 0).1 ∧
    Tendsto (fun u => unitEdge ((orbit masses₃ 3 z u).1 - (orbit masses₃ 3 z u).2.2))
      (𝓝[≠] (0:ℝ)) (𝓝 arrow) ∧
    Tendsto (fun u => ‖(orbit masses₃ 3 z u).1 - (orbit masses₃ 3 z u).2.2‖^3 / u^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (9*(masses₃.G*(masses₃.m₃+masses₃.m₁)/2))) := by
  obtain ⟨z,H⟩ := from_seed (third_valid 3) third_size.1 third_spin
  have h : r₃ (z 0) = 0 := by rw [H.initial]; norm_num [r₃,third]
  refine ⟨z,H,?_,?_,?_⟩
  · rw [H.run.starts.1]
    exact (H.run.valid 0).equal₃.mpr h
  · have hd := H.run.direction₃ h
    rw [clock_zero,H.initial] at hd
    rw [←direction]
    exact hd
  simpa only [clock_zero,sub_zero] using H.run.collision₃ h

end Examples

end ThreeBody.Space
