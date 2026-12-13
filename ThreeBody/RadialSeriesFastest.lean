module

public import ThreeBody.RadialSeriesKinetic

/-! # Only a pure common contraction can attain the lower clock -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Sundman.RadialSeries

variable {e k r d t x y z a b f v u T s : ℝ} {n m : ℕ} {I R U B : ℝ → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Masses} {Q V : Bodies E} {q w : ℝ → Bodies E}

lemma inward_everywhere (H : Total M T q w) (he : 0 ≤ M.energyOf (q 0) (w 0))
    (ht : t ∈ Ico 0 T) (hg : ordinary (q t)) : M.relative (q t) (w t) < 0 := by
  obtain ⟨W,hw,A⟩ := H.scalar
  have h := A.shrinking he ht
  rcases ht.1.eq_or_lt with rfl|hp
  · simpa only [hw,mul_zero,add_zero] using h
  rwa [rate_identity H A ⟨hp,ht.2⟩ hg] at h

/-- Equality characterizes a pure common contraction throughout the
motion. Any change of shape, even at one regular instant, delays the
collision strictly beyond the initial lower estimate. -/
theorem fastest_iff (H : Total M T q w) (he : 0 ≤ M.energyOf (q 0) (w 0)) :
    T = earliest M (q 0) (w 0) ↔
    ∀ t ∈ Ico 0 T, ordinary (q t) → contracts (q t) (w t) := by
  rw [fastest_kinetic H he]
  exact ⟨fun h t ht hg => (radial_eq (H.earlier t ht)
      (inward_everywhere H he ht hg)).mp (h t ht hg),
    fun h t ht hg => (radial_eq (H.earlier t ht)
      (inward_everywhere H he ht hg)).mpr (h t ht hg)⟩

theorem strictly_later (H : Total M T q w) (he : 0 ≤ M.energyOf (q 0) (w 0))
    (ht : t ∈ Ico 0 T) (hg : ordinary (q t)) (hc : ¬ contracts (q t) (w t)) :
    earliest M (q 0) (w 0) < T := by
  exact (dates H he).1.lt_of_ne (fun h => hc ((fastest_iff H he).mp h.symm t ht hg))

theorem strictly_later_start (H : Total M T q w) (he : 0 ≤ M.energyOf (q 0) (w 0))
    (hc : ¬ contracts (q 0) (w 0)) : earliest M (q 0) (w 0) < T :=
  strictly_later H he (left_mem_Ico.mpr H.time) H.start hc

end ThreeBody.Sundman.RadialSeries
