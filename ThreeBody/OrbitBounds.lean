module

public import ThreeBody.OrbitRegular

/-! # The estimates needed for the comparison apply to each physical branch -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

namespace Far
open Axis
variable {a b c d e h k u l n j z : ℝ} {ι : Type*} {L : Filter ι}

open Oblique
variable {U : Set Chart.Point} {D D₁ D₂ : ReleaseData E M} {C v₀ C₁ C₂ v₁ v₂ σ : ℝ → ℝ}

namespace Regular
variable (N : Regular D k U C v₀)
include N

lemma terminal : D.track.H D.T = 0 := by
  have hs := N.toBand.spin_end
  simp only [endpointSpin,N.binary,lt_self_iff_false,ite_false] at hs
  exact tendsto_nhds_unique (end_tendsto D.first.time N.closedH) hs

lemma startC : C 0 = D.track.C 0 := N.angleEq N.toLaw.start
lemma startV : v₀ 0 = 0 := (N.velEq N.toLaw.start).trans D.vOut_zero

lemma bounds (ht : t ∈ Ioo 0 D.T) :
    |C t| ≤ allowance M k ∧ |D.track.S t| ≤ allowance M k ∧
    |D.rOut t| ≤ allowance M k ∧ |v₀ t| ≤ allowance M k ∧
    |D.track.j t| ≤ allowance M k ∧ |D.W t| ≤ allowance M k ∧
    |D.track.g t| ≤ allowance M k := by
  obtain ⟨hk,hv,hcap,_,_⟩ := allowances M k
  have h₁ := (cap_bounds M).2.2.2.trans hcap
  have h := Ioo_subset_Ico_self ht
  obtain ⟨hc,hs⟩ := N.toLaw.on_circle h
  obtain ⟨hr,hw⟩ := N.patch.size _ (N.all _ ht)
  rw [Chart.W_real M D h] at hw
  have hj := N.recoil _ ht
  rw [N.angleEq h,abs_of_nonneg hj.1]
  exact ⟨hc.trans h₁,hs.trans h₁,hr.trans hk,
    (N.vBound _ ht).trans ((mul_le_mul_of_nonneg_left N.cap N.patch.positive.le).trans hv),
    hj.2.trans hcap,hw.trans hk,(N.torque _ ht).trans hcap⟩

lemma spinBound (ht : t ∈ Ioo 0 D.T) :
    |D.track.H t| ≤ allowance M k * D.ε^3 * D.track.a t^2 :=
  (N.spin_decay _ ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (allowances M k).2.2.2.2 (pow_pos D.small _).le) (sq_nonneg _))

lemma dAngle (ht : t ∈ Ioo 0 D.T) :
    HasDerivAt C (D.track.H t * D.track.S t * (1 / D.track.a t ^ 2 + D.track.j t)) t := by
  apply (N.dC _ ht).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
  exact N.angleEq (Ioo_subset_Ico_self hr)

lemma dVel (ht : t ∈ Ioo 0 D.T) : HasDerivAt v₀ (D.ε^3 * D.W t) t := by
  apply (D.dvOut ht).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
  exact N.velEq (Ioo_subset_Ico_self hr)

end Regular

end Far

end ThreeBody.Release
