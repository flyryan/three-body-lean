module

public import ThreeBody.SpaceFlyoutCoulombBarrier

/-! # Duration-free control from the first return to a larger normalized size -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace Forward
variable (j : Forward M e D f)

lemma first_level {p : ℝ → ℝ} (hp : ∀ t ≥ s, ContinuousAt p t) (ht : s ≤ t) (hx : b ≤ p t) :
    ∃ u ∈ Icc s t, b ≤ p u ∧ ∀ v ∈ Ioo s u, p v < b := by
  have hc : Continuous (fun v => p (max s v)) :=
    continuous_iff_continuousAt.mpr fun v =>
      (hp _ (le_max_left _ _)).comp (continuousAt_const.max continuousAt_id)
  let A := Icc s t ∩ ((fun v => p (max s v)) ⁻¹' Ici b)
  have he : IsCompact A := isCompact_Icc.inter_right (isClosed_Ici.preimage hc)
  have hb : t ∈ A := ⟨right_mem_Icc.mpr ht,show b ≤ p (max s t) by rwa [max_eq_right ht]⟩
  obtain ⟨u,⟨hr,hu⟩,hl⟩ := he.exists_isLeast ⟨_,hb⟩
  change b ≤ p (max s u) at hu
  rw [max_eq_right hr.1] at hu
  refine ⟨u,hr,hu,fun v hv => lt_of_not_ge fun hn => hv.2.not_ge (hl ?_)⟩
  exact ⟨⟨hv.1.le,hv.2.le.trans hr.2⟩,show b ≤ p (max s v) by rwa [max_eq_right hv.1.le]⟩

include j

lemma finite_level (hb : ¬Tendsto (score M e f) atTop atTop) :
    ∃ a ≥ kappa M, Tendsto (score M e f) atTop (𝓝 a) := by
  obtain ⟨K,hK⟩ : ∃ K : ℝ, ∀ᶠ s in atTop, score M e f s ≤ K := by
    by_contra hn
    exact hb (j.unlimited hn)
  obtain ⟨T,hT⟩ := eventually_atTop.1 (((eventually_ge_atTop (0:ℝ)).and j.expanding).and hK)
  let b := fun t => score M e f (max T t)
  have hm : Monotone b := fun s t ht =>
    j.increasing (hT _ (le_max_left T s)).1.1 (hT _ (le_max_left T s)).1.2
      (max_le_max_left T ht)
  have hc : BddAbove (range b) :=
    ⟨K,forall_mem_range.mpr fun _ => (hT _ (le_max_left _ _)).2⟩
  have hl : Tendsto (score M e f) atTop (𝓝 (⨆ t, b t)) :=
    (tendsto_atTop_ciSup hm hc).congr' ((eventually_ge_atTop T).mono
      fun _ ht => by simp only [b,max_eq_right ht])
  exact ⟨_,ge_of_tendsto hl j.floor,hl⟩

lemma edge_change (hs : 0 ≤ s) (hd : 0 < dilationAt M f s)
    (hk : kappa M ≤ score M e f s)
    (hK : 0 < b) (hu : ∀ u ≥ s, score M e f u ≤ b-kappa M)
    (ht : s ≤ t) (hp : cutoff M b ≤ portion M f t) :
    ∃ u ∈ Icc s t, kappa M * cutoff M b ≤
      kappa M * portion M f s + 4*(score M e f u-score M e f s) := by
  obtain ⟨u,hus,hp',hv⟩ := first_level
    (fun _ ha => j.portion_cont (hs.trans ha)) ht hp
  have hi : 4*score M e f s-kappa M*portion M f s ≤
      4*score M e f u-kappa M*portion M f u := by
    apply j.compare (p:=fun v => 4*score M e f v-kappa M*portion M f v) hs hus.1
    · exact fun _ h => ((j.score_cont (hs.trans h.1)).const_mul 4).sub
        ((j.portion_cont (hs.trans h.1)).const_mul _)
    intro v h ho
    have h₀ := hs.trans h.1.le
    have hl : b < potential M f v :=
      lt_of_not_ge fun hn => (hv _ h).not_ge (j.floor_edge h₀ ho hK hn)
    exact j.barrier_rate h₀ ho (hd.trans_le (j.momentum hs h.1.le))
      (hk.trans (j.increasing hs hd h.1.le)) (by linarith only [hl,hu _ h.1.le])
  exact ⟨u,hus,by linarith only [hi,mul_le_mul_of_nonneg_left hp' (kappa_pos M).le]⟩

end Forward

end Tidal.LongRange

end ThreeBody.Space
