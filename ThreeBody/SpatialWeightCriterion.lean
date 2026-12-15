module

public import ThreeBody.SpatialWeightEvents

/-! # A necessary and sufficient local test on every collision setting -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Weight
open Variation Spacing Tube Wait MeasureTheory
variable {k l b T s t δ ρ c a z h R ε C : ℝ} {φ w : ℝ → ℝ} {H : Curve φ} {E U : Set ℝ}
variable {μ : Measure ℝ} [IsFiniteMeasure μ]
lemma point_event (H : Curve φ) (n : ℕ) :
    Event φ (fun R => Icc (H.contact n-√R) (H.contact n+√R)) := by
  have hs : Tendsto (fun R : ℝ => √R) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa using radius (by norm_num : (0:ℝ) < 1)
  filter_upwards [hs.eventually (around_contact H n),self_mem_nhdsWithin] with R hr hp
  rw [sq_sqrt (show 0 ≤ R from le_of_lt hp)] at hr
  exact ⟨measurableSet_Icc,hr⟩

omit [IsFiniteMeasure μ] in
lemma Agreement.sparse (h : Agreement φ μ a) (H : Curve φ) : Sparse H μ := by
  intro n
  have ht := h _ (point_event H n)
  have hp := ht.add (root_ratio.const_mul (2*a))
  rw [mul_zero,add_zero] at hp
  refine (hp.comp square).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  simp only [Function.comp_apply,Real.sqrt_sq hr'.le,window _ hr'.le]
  rw [←Real.rpow_natCast_mul hr'.le 2,show ((2:ℕ):ℝ)*(1/3) = 2/3 by norm_num]
  ring

/-- With a local density at the accumulation velocity, no assumptions
elsewhere are needed beyond this test at each individual contact. -/
theorem criterion (g : Laws H c) (ha : 0 ≤ a) (ht : Flat μ H.tuned a) :
    Rate H c μ a ↔ Sparse H μ :=
  ⟨fun hr => (hr.agree g ha ht).sparse H, fun hs => (hs.agree g ha ht).rate g⟩

theorem every_event (g : Laws H c) (ha : 0 ≤ a) (ht : Flat μ H.tuned a) :
    Rate H c μ a ↔ Agreement φ μ a :=
  ⟨fun hr => hr.agree g ha ht, fun hu => hu.rate g⟩

end Tidal.Shooting.Slow.Weight

end ThreeBody.Space
