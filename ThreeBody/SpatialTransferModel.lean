module

public import ThreeBody.SpatialTransferAdjacent

/-! # Masses at a fixed total lighter weight -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Transfer
open Rarity.Arc
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}

variable {W : ℝ} {P : Masses}

structure Weights (G q W s : ℝ) (M : Masses) : Prop where
  gravity : M.G=G
  first : M.m₁=q*W
  second : M.m₂=s*W
  third : M.m₃=(1-s)*W

lemma Weights.unique (h : Weights G q W s M) (g : Weights G q W s P) : M=P := by
  have a := h.first.trans g.first.symm
  have b := h.second.trans g.second.symm
  have c := h.third.trans g.third.symm
  have d := h.gravity.trans g.gravity.symm
  cases M
  cases P
  congr

lemma scaled (hs : Room s) (hw : 0<W) :
    parameter (s*W) ((1-s)*W)=parameter s (1-s) := by
  have hn := sub_ne_zero.mpr hs.ordered.ne
  unfold parameter
  rw [←sub_mul]
  field_simp

theorem model (hg : 0<G) (hq : 1≤q) (hw : 0<W) (hs : Room s) :
    ∃ M, Weights G q W s M ∧ heaviest M=M ∧ ratio M=q ∧
      (price M 16 ↔ q<edge s) ∧ (price M 18 ↔ edge s≤q) := by
  obtain ⟨M,hm,hb,hc,ht,hh,hk,hr⟩ := set_ratio (mul_pos hs.pos hw)
    (mul_pos hs.other hw) hg hq (scaled hs hw)
  have h := (none_here hs).diagram (M:=M) (by rwa [hh]) (unequal hs.pos hs.other hs.ordered.ne)
  rw [hh,hr] at h
  refine ⟨M,⟨ht,hm.trans (by ring),hb,hc⟩,hh,hr,h.1,?_⟩
  simpa only [Finset.empty_union,Finset.notMem_empty,not_false_eq_true,and_true,edge]
    using h.2.1

end Transfer
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
