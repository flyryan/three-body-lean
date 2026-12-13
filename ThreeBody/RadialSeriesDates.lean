module

public import ThreeBody.RadialSeriesWindow
public import ThreeBody.CollapseClock

/-! # A two-sided collapse time theorem for physical motions -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Sundman.RadialSeries

variable {e k r d t x y z a b f v u T s : ℝ} {n m : ℕ} {I R U B : ℝ → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Masses} {Q V : Bodies E} {q w : ℝ → Bodies E}

def fitted (M : Masses) (Q V : Bodies E) :=
  effective (M.energyOf Q V) (M.spread Q) (M.relative Q V)

def earliest (M : Masses) (Q V : Bodies E) :=
  radialTime (M.energyOf Q V) (fitted M Q V) (M.spread Q)

def latest (M : Masses) (Q V : Bodies E) :=
  radialTime (M.energyOf Q V) (kappa M) (M.spread Q)

theorem binding_floor (H : Total M T q w) :
    ∀ t ∈ Ioo 0 T, ordinary (q t) →
      kappa M ≤ (M.spread (w t)/2-M.energyOf (q 0) (w 0))*√(M.spread (q t)) := by
  intro t ht hg
  rw [← H.conservation (Ioo_subset_Ico_self ht) hg]
  simp only [Masses.energyOf,sub_sub_cancel]
  exact minimum M hg

theorem fitted_ge (H : Total M T q w) (he : 0 ≤ M.energyOf (q 0) (w 0)) :
    kappa M ≤ fitted M (q 0) (w 0) := by
  have h := H.radial_bound he
  rw [Masses.inward,neg_sq] at h
  exact (le_effective (size_pos M H.start)).mpr h

/-- The time of total collision, starting from arbitrary positions and
velocities, assuming a nonnegative-energy collapse. No prior count of
binary collisions, no planarity and no condition on shape are required. -/
theorem dates (H : Total M T q w) (he : 0 ≤ M.energyOf (q 0) (w 0)) :
    T ∈ Icc (earliest M (q 0) (w 0)) (latest M (q 0) (w 0)) := by
  obtain ⟨W,hw,A⟩ := H.scalar
  have h := window A he (kappa_pos M) (binding_floor H) (kinetic H A)
    (left_mem_Ico.mpr A.time)
  simp only [hw,mul_zero,add_zero,sub_zero] at h
  exact h

end ThreeBody.Sundman.RadialSeries
