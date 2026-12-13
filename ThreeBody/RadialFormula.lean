module

public import ThreeBody.LaunchCounts

/-! # The two velocities and the time, explicitly in the starting data -/
@[expose] public section
noncomputable section
open Set Real
namespace ThreeBody
open Sundman
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {Q V : Bodies E} {b : E} {c e T : ℝ}

namespace Masses

theorem center_attach (M : Masses) (b u w : E) : M.center (M.attach b u w) = b := by
  have ht := M.total_pos
  unfold center attach middle
  match_scalars <;> field_simp <;> unfold total <;> ring

/-- Give the center the requested velocity and every edge the
specified fractional contraction rate. A negative rate expands. -/
def launchAtRate (M : Masses) (Q : Bodies E) (b : E) (c : ℝ) :=
  M.attach b ((-c) • leftGap Q) ((-c) • rightGap Q)

theorem launch_center (M : Masses) (Q : Bodies E) (b : E) (c : ℝ) :
    M.center (M.launchAtRate Q b c) = b := M.center_attach _ _ _

theorem launch_radial (M : Masses) (Q : Bodies E) (b : E) (c : ℝ) :
    Radial Q (M.launchAtRate Q b c) c := M.attach_gaps _ _ _

theorem launch_energy (M : Masses) (Q : Bodies E) (b : E) (c : ℝ) :
    M.energyOf Q (M.launchAtRate Q b c) = c^2*M.spread Q/2-M.binding Q := by
  rw [energyOf,(M.launch_radial Q b c).kinetic]

def unsignedRate (M : Masses) (Q : Bodies E) (e : ℝ) :=
  √(2*(e+M.binding Q)/M.spread Q)

theorem rate_iff (hi : 0 < M.spread Q) (he : -M.binding Q ≤ e) :
    c^2*M.spread Q/2-M.binding Q = e ↔
      c = M.unsignedRate Q e ∨ c = -M.unsignedRate Q e := by
  have hp := div_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num)
    (show 0 ≤ e+M.binding Q by linarith only [he])) hi.le
  rw [← sq_eq_sq_iff_eq_or_eq_neg,unsignedRate,sq_sqrt hp,eq_div_iff hi.ne']
  constructor <;> intro h <;> linarith only [h]

end Masses

namespace Sundman
open Masses
variable [ProperSpace E] {C : Arc}

/-- Construct the velocity triple and the precise duration from a
signed rate at the energy of the comparison arc. -/
theorem radial_launch (hq : triangle Q) (heq : Uniform.equilateral Q)
    (hc : C.k = kappa M) (he : c^2*M.spread Q/2-M.binding Q = C.e) (b : E) :
    Collapse M Q b (C.reading (M.spread Q) (c*M.spread Q)) (M.launchAtRate Q b c) := by
  have hh := (M.launch_energy Q b c).trans he
  have hr := M.launch_radial Q b c
  obtain ⟨t,H⟩ := radial_negative hq heq (hh.trans_lt C.neg) hr
  rw [M.launch_center] at H
  rw [← hr.inward M,← H.equilateral_time hq heq hc hh.symm]
  exact H

/-- A direct launch at any physically possible negative energy is
exactly one of the two explicit signed choices. They coincide at rest. -/
theorem negative_formula (hq : triangle Q) (heq : Uniform.equilateral Q)
    (hc : C.k = kappa M) (he : -M.binding Q ≤ C.e) :
    (Collapse M Q b T V ∧ M.energyOf Q V = C.e) ↔
      ∃ c : ℝ, (c = M.unsignedRate Q C.e ∨ c = -M.unsignedRate Q C.e) ∧
        V = M.launchAtRate Q b c ∧ T = C.reading (M.spread Q) (c*M.spread Q) := by
  have hi := Placement.size_pos M (⟨Q,hq⟩ : Placement E)
  constructor
  · rintro ⟨H,h⟩
    have hr := H.radial_of_equilateral hq heq
    have hh := H.equilateral_time hq heq hc h.symm
    rw [hr.inward] at hh
    rw [energyOf,hr.kinetic] at h
    exact ⟨_,(rate_iff hi he).mp h,hr.unique (M.launch_radial _ _ _) (H.1.trans
      (M.launch_center _ _ _).symm),hh⟩
  rintro ⟨c,hs,rfl,rfl⟩
  have hh := (rate_iff hi he).mpr hs
  exact ⟨radial_launch hq heq hc hh b,(M.launch_energy _ _ _).trans hh⟩

end Sundman
end ThreeBody
