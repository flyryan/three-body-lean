module

public import ThreeBody.ObliqueFallAngle
public import ThreeBody.ObliqueCommonGap

/-! # Uniform control for binary tracks, including synchronization -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

lemma Stable.toFall (N : Stable P s K Tmax) (hb : P.a P.T = 0)
    (hε : (fallCap K Tmax * P.ε^3)^2 < s/4) : Fall P s K Tmax := by
  have hm := N.strict_fall hb hε
  refine ⟨N.toBand,hb,fun _ h => N.binary_inward hb hε h,?_,fun _ h => N.kinetic_lower hb hε h,
    fun _ h => N.binary_spin hb (Ioo_subset_Ico_self h),hm,N.extend_angle hb⟩
  intro t ht
  exact ⟨N.gap _ (Ioo_subset_Ico_self ht),
    (hm (left_mem_Icc.mpr N.time.le) (Ioo_subset_Icc_self ht) ht.1).trans_eq N.unit⟩

namespace Window
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {M δ v : ℝ}
variable (A : Window L p s lam K Tmax M)
include A


theorem fall (hb : ∀ᶠ i in L, (p i).a (p i).T = 0) :
    ∀ᶠ i in L, Fall (p i) s K Tmax := by
  have hs := A.strength
  have hh := (A.thin_cube.const_mul (fallCap K Tmax)).pow 2
  rw [mul_zero,zero_pow (by decide : 2 ≠ 0)] at hh
  filter_upwards [A.stable,hb,hh.eventually (gt_mem_nhds (by positivity : 0 < s/4))]
    with i N h hε
  exact N.toFall h hε

theorem binary_angle (hb : ∀ᶠ i in L, (p i).a (p i).T = 0) (d : ℝ) (hd : 0 < d) :
    ∀ᶠ i in L, ∀ t ∈ Ico 0 (p i).T, |(p i).C t| < d := by
  have hu := A.remove_scale (A.binary_limit hb)
  have hh := ((A.thin_cube.mul_const (fallRate K Tmax)).mul_const Tmax).add hu.abs
  rw [zero_mul,zero_mul,abs_zero,zero_add] at hh
  filter_upwards [A.stable,hb,hh.eventually (gt_mem_nhds hd)] with i N h hε
  exact fun _ ht => lt_of_le_of_lt (N.deviation h ht) hε

end Window

end ThreeBody.Release.Oblique
