module

public import ThreeBody.SupportWait

/-! # Energy and elapsed time for two supported regular falls -/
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
variable (H : Support D T P R) (G : Support D S Q B)
include H G

theorem energy_lt [Nonempty ι] (hp : Rest P) (hq : Rest Q)
    (hm : Match P T Q S) (ht : S < T) : Q.h D 0 < P.h D 0 := by
  by_contra! h
  rw [hq.binding] at h
  let r := T-S
  have hr : r ∈ Ioo 0 T := ⟨sub_pos.mpr ht,sub_lt_self _ G.time⟩
  have he : r+S = T := sub_add_cancel T S
  have hL := H.cut hr.1.le G.time he
  have hM : Match (later P r) S Q S := by
    intro A
    unfold later
    dsimp only
    rw [he]
    exact hm A
  have hw := H.wait_positive hp (G.regular _ (Ico_subset_Icc_self G.start)) h hr
  have hc := hL.common_end G hM G.start
  have hn := G.nonpos _ G.start ((later P r).x 0) ((later P r).y 0)
  have hl : (later P r).radial 0 = P.radial r := by simp [Path.radial,later]
  unfold both at hc
  simp only [hl,hq.radial,add_zero] at hc
  exact hw.not_ge (le_trans (le_add_of_nonneg_right (sub_nonneg.mpr hn)) hc)

theorem history [Nonempty ι] (hp : Rest P) (hq : Rest Q)
    (hm : Match P T Q S) (he : P.h D 0 = Q.h D 0) :
    T = S ∧ ∀ i, D.sep (Q.x 0) (Q.y 0) i = D.sep (P.x 0) (P.y 0) i := by
  rcases lt_trichotomy S T with h|h|h
  · exact ((H.energy_lt G hp hq hm h).ne he.symm).elim
  · subst S
    exact ⟨rfl,H.lengths G hp hq hm⟩
  exact ((G.energy_lt H hq hp hm.symm h).ne he).elim

end Support

end ThreeBody.Brake
