module

public import ThreeBody.SpaceRarityClosed

/-! # Attainment of the largest possible offset -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Locator Set
variable {k t a b r s n : ℝ}
open Filter
open scoped Topology

structure Peak (k r : ℝ) : Prop where
  curve : 1<k
  pos : 0<r
  mem : feasible k r
  bound : ∀ s, feasible k s → s≤r

lemma Peak.limit (h : Peak k r) : r<1 := limited h.curve h.mem

lemma Peak.unique (h : Peak k r) (g : Peak k s) : r=s :=
  le_antisymm (g.bound r h.mem) (h.bound s g.mem)

/-- There is a strictly positive largest admissible offset, including
when the final admissible point lies at zero velocity slack. -/
theorem attained (hk : 1<k) : ∃ r, Peak k r := by
  obtain ⟨x,hx,gx⟩ := positive_trial hk
  let C := {r : ℝ | 0<r ∧ feasible k r}
  have hc : IsCompact (_root_.closure C) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal
      (s:=C) (t:=Icc (0:ℝ) 1) (fun _ h => ⟨h.1.le,(limited hk h.2).le⟩) isClosed_Icc)
  have hc₁ : x∈_root_.closure C := subset_closure ⟨hx,gx⟩
  obtain ⟨r,hr,hm⟩ := hc.exists_isGreatest ⟨x,hc₁⟩
  have hr₀ := hx.trans_le (hm hc₁)
  obtain ⟨R,hR,hcR⟩ := mem_closure_iff_seq_limit.mp hr
  refine ⟨r,hk,hr₀,feasible_limit (K:=fun _ => k) hk hr₀ tendsto_const_nhds hcR
    (fun _ => hk) (fun i => (hR i).1) (fun i => (hR i).2),?_⟩
  intro s hg
  rcases le_or_gt s 0 with hs|hs
  · exact hs.trans hr₀.le
  exact hm (subset_closure ⟨hs,hg⟩)

def summit (k : ℝ) : ℝ :=
  if hk : 1<k then (attained hk).choose else 0

lemma peak (hk : 1<k) : Peak k (summit k) := by
  rw [summit,dite_eq_left hk]
  exact (attained hk).choose_spec

lemma summit_pos (hk : 1<k) : 0<summit k := (peak hk).pos

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
