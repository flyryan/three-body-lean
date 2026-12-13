module

public import ThreeBody.SupportCompare

/-! # A supported Newtonian motion cannot wait on any time interval -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Brake
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S t r : ℝ} {P Q : Path E} {R B : ℝ → Form}

namespace Support

def wait (P : Path E) (R : ℝ → Form) (x y : E) (t : ℝ) :=
  P.radial t - (R t).Q x y

def rate (D : Euler ι) (P : Path E) (R : ℝ → Form) (x y : E) (t : ℝ) :=
  P.energy2 t - D.V (P.x t) (P.y t) +
    (‖(R t).X x y‖^2 + ‖(R t).Y x y‖^2) + (D.force (P.x t) (P.y t)).Q x y

variable (H : Support D T P R)
include H

lemma wait_deriv (ht : t ∈ Ico 0 T) (x y : E) :
    HasDerivAt (wait P R x y) (rate D P R x y t) t := by
  convert! (H.radial_deriv (Ico_subset_Icc_self ht)).sub ((H.jet _ ht).fixed x y) using 1
  unfold rate
  ring

lemma rate_bound {x y : E} (hx : D.Regular x y)
    (he : P.h D 0 ≤ -D.V x y) (ht : t ∈ Ico 0 T) :
    2*P.energy2 t ≤ rate D P R x y t := by
  have hu := Ico_subset_Icc_self ht
  have hd := D.defect_nonneg (H.regular _ hu) hx
  have hp := (H.energy hu).trans_le he
  unfold Euler.defect at hd
  unfold Path.h at hp
  unfold rate
  linarith only [hp,hd,sq_nonneg ‖(R t).X x y‖,sq_nonneg ‖(R t).Y x y‖]

theorem cannot_wait [Nonempty ι] (hr : r ∈ Ioo 0 T)
    (hz : ∀ t ∈ Ioo 0 r, P.energy2 t ≤ 0) : False := by
  have h (u) (hu : u ∈ Ioo 0 r) : P.v u = 0 ∧ P.w u = 0 := by
    have hh := hz u hu
    have hw := (add_eq_zero_iff_of_nonneg (sq_nonneg ‖P.v u‖)
      (sq_nonneg ‖P.w u‖)).mp (le_antisymm hh (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hw.1), norm_eq_zero.mp (sq_eq_zero_iff.mp hw.2)⟩
  obtain ⟨u,h₁,h₂⟩ := exists_between hr.1
  have hu : u ∈ Icc 0 T := ⟨h₁.le,(h₂.trans hr.2).le⟩
  have hd : HasDerivAt P.radial 0 u := by
    apply (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds h₁ h₂] with t ht
    simp [Path.radial,(h t ht).1,(h t ht).2]
  exact (sub_neg.mpr ((hz u ⟨h₁,h₂⟩).trans_lt
    (D.positive (H.regular _ hu)))).ne ((H.radial_deriv hu).unique hd)

theorem wait_positive [Nonempty ι] (hp : Rest P) {x y : E} (hx : D.Regular x y)
    (he : P.h D 0 ≤ -D.V x y) (hr : r ∈ Ioo 0 T) : 0 < wait P R x y r := by
  have hm : MonotoneOn (wait P R x y) (Ico 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
    · exact fun _ ht => (H.wait_deriv ht x y).continuousAt.continuousWithinAt
    · rw [interior_Ico]
      exact fun _ ht =>
        (H.wait_deriv (Ioo_subset_Ico_self ht) x y).differentiableAt.differentiableWithinAt
    rw [interior_Ico]
    intro t ht
    have hu := Ioo_subset_Ico_self ht
    rw [(H.wait_deriv hu x y).deriv]
    exact le_trans (mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (H.rate_bound hx he hu)
  have h₀ : 0 ≤ wait P R x y 0 := by rw [wait,hp.radial]; exact sub_nonneg.mpr (H.nonpos _ H.start x y)
  by_contra! hn
  apply H.cannot_wait hr
  intro t ht
  have hd : HasDerivAt (wait P R x y) 0 t := by
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    have hw : u ∈ Ico 0 T := ⟨hu.1.le,hu.2.trans hr.2⟩
    exact le_antisymm ((hm hw (Ioo_subset_Ico_self hr) hu.2.le).trans hn)
      (h₀.trans (hm H.start hw hu.1.le))
  have ht' : t ∈ Ico 0 T := ⟨ht.1.le,ht.2.trans hr.2⟩
  linarith only [H.rate_bound hx he ht',(H.wait_deriv ht' x y).unique hd]

end Support

end ThreeBody.Brake
