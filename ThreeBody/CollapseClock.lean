module

public import ThreeBody.Equilateral

/-! # Bounds on the time to collision from the initial state -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Sundman

/-- The three-quarter power of the centered moment of inertia. -/
def clock (i : ℝ) := Real.sqrt i * Real.sqrt (Real.sqrt i)

lemma clock_derivative {I : ℝ → ℝ} {t r : ℝ} (hi : 0 < I t) (hd : HasDerivAt I (2*r) t) :
    HasDerivAt (fun s => clock (I s)) (3*r/(2*Real.sqrt (Real.sqrt (I t)))) t := by
  have h := Real.sqrt_pos.mpr hi
  have h' := Real.sqrt_pos.mpr h
  have hs := hd.sqrt hi.ne'
  convert! hs.mul (hs.sqrt h.ne') using 1
  field_simp
  nlinarith only [congrArg (fun x => r*x) (Real.sq_sqrt h.le)]

lemma compare_rate {k i r : ℝ} (hi : 0 < i) (hk : 0 < k) (hr : r < 0) :
    3*Real.sqrt (2*k)/2 ≤ -(3*r/(2*Real.sqrt (Real.sqrt i))) ↔
      2*k*Real.sqrt i ≤ r^2 := by
  have hs : 0 < Real.sqrt (Real.sqrt i) := by positivity
  rw [← neg_div,le_div_iff₀ (by positivity)]
  have h₁ : 0 ≤ 3*Real.sqrt (2*k)/2*(2*Real.sqrt (Real.sqrt i)) := by positivity
  have h₂ : 0 ≤ -(3*r) := by linarith only [hr]
  rw [←sq_le_sq₀ h₁ h₂]
  simp only [mul_pow,div_pow,neg_sq,Real.sq_sqrt (show 0 ≤ 2*k by positivity),
    Real.sq_sqrt (Real.sqrt_nonneg i)]
  constructor <;> intro h <;> linarith only [h]

namespace Approach
variable {T e k : ℝ} {good : ℝ → Prop} {I W K : ℝ → ℝ}
variable (H : Approach T e good I W K)
include H

theorem clock_bound (he : 0 ≤ e) (hp : 0 < k)
    (hk : ∀ t ∈ Ioo 0 T, good t → k ≤ (K t/2-e) * Real.sqrt (I t)) :
    3*Real.sqrt (2*k)/2 * T ≤ clock (I 0) := by
  let f := fun t => -(clock (I t))
  have hc : ContinuousOn f (Icc 0 T) := (H.size.sqrt.mul H.size.sqrt.sqrt).neg
  have hh : 3*Real.sqrt (2*k)/2*(T-0) ≤ f T-f 0 := by
    apply H.pieces.slope le_rfl le_rfl H.time.le hc
    intro t ht hg
    have hu := Ioo_subset_Ico_self ht
    have hi := H.positive _ hu
    refine ⟨_,?_,(clock_derivative hi (H.size_deriv _ ht hg)).neg⟩
    apply (compare_rate hi hp (H.shrinking he hu)).mpr
    linarith only [H.radial_bound he hk hu,mul_nonneg he hi.le]
  simpa [f,clock,H.collision] using hh

end Approach

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Variational (independent)
variable {M : Masses} {F : Gaps} {T a t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

/-- Any nonnegative-energy collapse, with any number of earlier lineups,
must occur no later than this time. The upper bound uses only the masses,
gravitational constant and initial size. -/
theorem Total.latest (H : Total M T q v) (he : 0 ≤ M.energyOf (q 0) (v 0)) :
    T ≤ 2 * clock (M.spread (q 0)) / (3 * Real.sqrt (2*kappa M)) := by
  obtain ⟨W,_,A⟩ := H.scalar
  have h := kappa_pos M
  apply (le_div_iff₀ (by positivity)).mpr
  suffices hh : 3 * Real.sqrt (2*kappa M) / 2 * T ≤ clock (M.spread (q 0)) by
    linarith only [hh]
  apply A.clock_bound he h
  intro s hs hg
  rw [← H.conservation (Ioo_subset_Ico_self hs) hg]
  simp only [Masses.energyOf,sub_sub_cancel]
  exact minimum M hg

theorem Total.earliest (H : Total M T q v) (he : 0 ≤ M.energyOf (q 0) (v 0)) :
    M.spread (q 0) / (2*M.inward (q 0) (v 0)) ≤ T := by
  have hd := H.inward_start he
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [H.deadline,mul_nonneg he (sq_nonneg T)]

end Sundman

end ThreeBody
