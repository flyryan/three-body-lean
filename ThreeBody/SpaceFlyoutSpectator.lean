module

public import ThreeBody.SpaceFlyoutChannel
public import ThreeBody.SpaceFlyoutBridgeLaw

/-! # Outer acceleration at and through binary contacts -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Ejection
open Detection (outerRadius innerRadius gravity rho slope height)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}

/-- The outer Jacobi vector is a constant multiple of the difference
between the spectator's position and the center of mass. -/
lemma centered_offset (M : Masses) (P : Triple3) :
    Flyout.offset M P = (M.total/(M.m₂+M.m₃)) • (P.1 - M.center P) := by
  have hp := (add_pos M.h₂ M.h₃).ne'
  apply smul_right_injective E hp
  change (M.m₂+M.m₃) • _ = (M.m₂+M.m₃) • _
  rw [Flyout.offset_eq,smul_sub,smul_add,smul_smul,smul_smul,
    Flyout.left_mul,Flyout.right_mul,smul_smul,mul_div_cancel₀ _ hp,
    smul_sub,Masses.center,smul_smul,mul_inv_cancel₀ M.total_pos.ne',one_smul,Masses.total]
  module

def jacobi (M : Masses) (f : ℝ → Triple3) (t : ℝ) := Flyout.offset M (f t)
def force (M : Masses) (f : ℝ → Triple3) (t : ℝ) := Flyout.offset M (M.accel (f t))

lemma spectator_diff (H : Physical M e f t) (hs : 0 < separation (f t)) :
    DifferentiableAt ℝ (jacobi M f) t := by
  obtain ⟨hb,hc⟩ := lt_min_iff.mp hs
  have hd : DifferentiableAt ℝ (fun s => (f s).1) t := by
    by_cases he : (f t).2.1 = (f t).2.2
    · exact (H.second he).1
    have ho := (ordinary_edges _).mpr
      ⟨norm_pos_iff.mp hb,sub_ne_zero.mpr (Ne.symm he),
        norm_pos_iff.mp (by rw [norm_sub_rev]; exact hc)⟩
    exact (H.regular ho).2.1.fst
  unfold jacobi
  simp only [centered_offset]
  exact (hd.sub H.center).const_smul (M.total/(M.m₂+M.m₃))

lemma pull_at {u : ℝ → E} (h : ContinuousAt u t) (hn : 0 < ‖u t‖) :
    ContinuousAt (fun s => pull (u s)) t :=
  ((h.norm.pow 3).inv₀ (pow_ne_zero 3 hn.ne')).smul h

lemma force_cont (H : Physical M e f t) (hs : 0 < separation (f t)) :
    ContinuousAt (force M f) t := by
  obtain ⟨hb,hc⟩ := lt_min_iff.mp hs
  unfold force
  simp only [Flyout.offset_accel]
  have ha := H.cont
  exact (((pull_at (ha.snd.fst.sub ha.fst) hb).const_smul (Flyout.left M)).add
    ((pull_at (ha.snd.snd.sub ha.fst) hc).const_smul (Flyout.right M))).const_smul (M.G*M.total)

lemma spectator_regular (A : Flight M e D f) (ht : t ∈ D)
    (ho : Sundman.ordinary (f t)) :
    HasDerivAt (deriv (jacobi M f)) (force M f t) t := by
  refine (Flyout.offset_deriv M ((A.laws t ht).regular ho).2.2).congr_of_eventuallyEq ?_
  filter_upwards [A.near ht,Sundman.ordinary_near (A.laws t ht).cont ho] with u hu hv
  exact (Flyout.offset_deriv M (hu.regular hv).2.1.hasDerivAt).deriv

/-- The internal B–C singularity does not enter the equation for
the outer Jacobi vector. This includes the contact instant itself. -/
lemma spectator_law (A : Flight M e D f) (ht : t ∈ D)
    (hs : 0 < separation (f t)) :
    HasDerivAt (deriv (jacobi M f)) (force M f t) t := by
  have H := A.laws t ht
  have hx := (separation_continuous.continuousAt.comp H.cont).eventually (lt_mem_nhds hs)
  exact restore_acceleration
    ((A.near ht |>.and hx).mono fun _ h => spectator_diff h.1 h.2)
    ((A.near ht |>.and hx).mono fun _ h => force_cont h.1 h.2)
    (((eventually_mem_set.mpr (A.isOpen.mem_nhds ht)).filter_mono nhdsWithin_le_nhds |>.and
      H.isolated).mono fun _ h => spectator_regular A h.1 h.2)

end Ejection
end Tidal

end ThreeBody.Space
