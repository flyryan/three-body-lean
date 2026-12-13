module

public import ThreeBody.ScaleClock

/-! # Every placed triangle has one free fall of any prescribed duration before alignment -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Slice
open Metric Topology
variable {I J e : ℝ} {X Y : Domain E M h} {s z : Triple}

open Family

theorem dated_distances [ProperSpace E] (M : Masses) (hg : genuine E s) (ht : 0 < T) :
    ∃ q v : ℝ → Bodies E, Drop M T q v ∧ distances (q T) = s := by
  obtain ⟨Q,hq,_⟩ := (show genuine E s from hg)
  obtain ⟨A⟩ := axes_of_triangle hq
  let P := family A M 1
  obtain ⟨a,ha,he⟩ := P.any_duration A hg ht
  let x := P.along A s a
  have hb : P.sample x = a • s := P.along_spec A hg ha
  have h₁ : 0 < P.clock x := he.symm ▸ mul_pos (factor_pos ha.1) ht
  have h₂ := P.rank_of_sample (show genuine E (P.sample x) by rw [hb];exact hg.scale ha.1)
  have H := (P.path x.1).truncate ⟨h₁,h₂⟩
  change P.clock x = factor a * T at he
  rw [sample,he] at hb
  rw [he] at H
  exact ⟨_,_,scaled_drop ha.1 ht H,scaled_finish ha.1 hb⟩

theorem determined_by_time (H : Drop M T q v) (G : Drop M T p w) (he : q T = p T) :
    EqOn q p (Icc 0 T) ∧ EqOn v w (Icc 0 T) := by
  have hh := (H.contact.clock G.contact (distances_eq.mp (congrArg distances he))).mp rfl
  exact (determined H G he hh).2

/-- Positions in the given coordinate system plus time since release
determine a unique motion up to observation. The energy is unrestricted.
The three labels must have stayed noncollinear, including at observation. -/
theorem dated_snapshot [ProperSpace E] (M : Masses) (hq : triangle Q) (ht : 0 < T) :
    ∃ q v : ℝ → Bodies E, Drop M T q v ∧ q T = Q ∧
      ∀ p w : ℝ → Bodies E, Drop M T p w → p T = Q →
        EqOn q p (Icc 0 T) ∧ EqOn v w (Icc 0 T) := by
  obtain ⟨q,v,H,he⟩ := dated_distances M (show genuine E (distances Q) from ⟨Q,hq,rfl⟩) ht
  obtain ⟨R,a,ha⟩ := (distances_eq.mp he).placement
  have G := place_drop H R a
  exact ⟨_,_,G,ha,fun _ _ K hk => determined_by_time G K (ha.trans hk.symm)⟩

end Slice

end ThreeBody.Release
