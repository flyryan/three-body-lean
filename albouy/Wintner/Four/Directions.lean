module

public import Four.Slope
public import Tilt.Frame

/-! Separating the contribution of the edges parallel to a chosen edge. -/
@[expose] public section
noncomputable section
namespace Four
open Tilt
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  {D : Derivation ℤ F F} {ι : Type} [Fintype ι]

theorem select_direction {a b c r : ι → F} {B C : F}
    (hn : D B ≠ 0 ∨ D C ≠ 0)
    (ha : ∀ i, a i ∈ still D) (hb : ∀ i, b i ∈ still D) (hc : ∀ i, c i ∈ still D)
    (lengths : ∀ i, (r i)^2 = form B C (a i) (b i))
    (law : ∀ d : F, ∑ i, (c i * (a i-d*b i)) * (r i)⁻¹ ^ 3 = 0) :
    ∑ i, (if b i = 0 then c i * a i * (r i)⁻¹ ^ 3 else 0) = 0 := by
  obtain ⟨U,inc,hu⟩ : ∃ U : ValuationSubring F, (still D).toSubring ≤ U.toSubring ∧
      (B ∉ U ∨ C ∉ U) := by
    rcases hn with m|m
    · obtain ⟨U,h,n⟩ := unbounded D m
      exact ⟨U,h,Or.inl n⟩
    obtain ⟨U,h,n⟩ := unbounded D m
    exact ⟨U,h,Or.inr n⟩
  obtain ⟨d,hd,H⟩ := one_slope inc hu
  refine small_const inc ((still D).sum_mem fun i _ => ?_) ?_
  · split
    next e =>
      have mr : r i ∈ still D := by
        apply (still_iff D).mpr
        apply constant_sq
        rw [lengths,form,e]
        simpa using (still_iff D).mp ((still D).pow_mem (ha i) 2)
      exact (still D).mul_mem ((still D).mul_mem (hc i) (ha i))
        (pow_mem ((still D).inv_mem mr) 3)
    exact (still D).zero_mem
  have eq := law d
  have sh (z : F) : z = z - ∑ i, (c i * (a i-d*b i)) * (r i)⁻¹ ^ 3 := by rw [eq,sub_zero]
  rw [sh (∑ i, if b i = 0 then c i * a i * (r i)⁻¹ ^ 3 else 0),←Finset.sum_sub_distrib]
  refine U.nonunits.sum_mem fun i _ => ?_
  by_cases e : b i = 0
  · simp [e]
  rw [ite_eq_right e,zero_sub]
  apply U.nonunits.neg_mem
  by_cases h : form B C (a i) (b i) ∈ U
  · rw [H _ _ (ha i) (hb i) e h,mul_zero,zero_mul]
    exact U.nonunits.zero_mem
  exact small_mul (inc ((still D).mul_mem (hc i)
    ((still D).sub_mem (ha i) ((still D).mul_mem hd (hb i)))))
    (small_cube (by rwa [lengths]))

end Four
