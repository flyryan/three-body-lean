module

public import SideLaw.Five
public import SideLaw.Rank

/-! # All changes of frame and the exceptional sign -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Space.Congruence

open ThreeBody.Release
open Sides
open Tidal.Ejection.Frame (send)
variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {R : E ≃ₗᵢ[ℝ] E} {x y z u v w : E} {t e : ℝ}

lemma observations_iff (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q) :
    Observations 2 f g ↔ rows P V = rows Q W := by
  have hf := dynamics H ho
  have hg := dynamics K hp
  rw [←show Three 2 (observed f) (observed g) ↔ Observations 2 f g from
    ⟨observe hf,convert_obs hf hg⟩,second hf hg,rows_iff,triple_inputs H,triple_inputs K]

/-- For a record that ever ceases to be equilateral there is no ambiguity
in the entire motion apart from a single change of frame. -/
theorem classify (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q) :
    History D F f g ↔ Together P V Q W D F f g ∨
      (Observations 2 f g ∧ ∀ t ∈ D, Equilateral (f t)) := by
  rw [←inputs H K ho hp,together_iff H K ho hp,criterion,
    observations_iff H K ho hp,←uniform_iff H ho,Sides.Match,and_or_left]

theorem fifth (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q)
    (hne : ∃ t ∈ D, ¬Equilateral (f t)) :
    Observations 5 f g ↔ Together P V Q W D F f g := by
  rw [five H K ho hp,classify H K ho hp]
  obtain ⟨s,hs,hn⟩ := hne
  exact or_iff_left (fun h => hn (h.2 s hs))

/-- Two derivatives already leave at most two distinct spatial motions,
modulo a single change of inertial frame on each motion. -/
theorem at_most_two {S Z : Triple3} {L : Set ℝ} {k : ℝ → Triple3}
    (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (J : MaximalFlight M S Z L k)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q) (hj : Sundman.ordinary S)
    (h : Observations 2 f g) (u : Observations 2 g k) :
    Together P V Q W D F f g ∨ Together Q W S Z F L g k ∨ Together P V S Z D L f k := by
  rw [together_iff H K ho hp,together_iff K J hp hj,together_iff H J ho hj,
      criterion,criterion,criterion]
  have hr := (observations_iff H K ho hp).mp h
  have hs := (observations_iff K J hp hj).mp u
  rcases two hr hs with ha|ha|ha
  · exact Or.inl ⟨hr,ha⟩
  · exact Or.inr (Or.inl ⟨hs,ha⟩)
  exact Or.inr (Or.inr ⟨hr.trans hs,ha⟩)

/-! ## Opposite signs of the angular datum -/

/-- Reflect the relative velocities about the common radial expansion.
The factor may have either sign. -/
def flipped (P V : Triple3) :=
  (2 * ⟪a P,a V⟫ / ⟪a P,a P⟫) • P - V

lemma edge_a (t : ℝ) : a (t • P - V) = t • a P - a V := by
  change t • P.2.1 - V.2.1 - (t • P.1 - V.1) = t • (P.2.1-P.1) - (V.2.1-V.1)
  rw [smul_sub]
  abel

lemma edge_b (t : ℝ) : b (t • P - V) = t • b P - b V := by
  change t • P.2.2 - V.2.2 - (t • P.2.1 - V.2.1) = t • (P.2.2-P.2.1) - (V.2.2-V.2.1)
  rw [smul_sub]
  abel

lemma edge_c (t : ℝ) : c (t • P - V) = t • c P - c V := by
  change t • P.1 - V.1 - (t • P.2.2 - V.2.2) = t • (P.1-P.2.2) - (V.1-V.2.2)
  rw [smul_sub]
  abel

theorem skew_flipped (P V : Triple3) : skew P (flipped P V) = -skew P V := by
  rw [skew,skew,flipped,edge_a,edge_b,inner_sub_right,inner_sub_left,
    real_inner_smul_left,real_inner_smul_right]
  ring

lemma same_data (h : t * ⟪x,x⟫ = 2 * ⟪x,v⟫) :
    data x (t • x - v) = data x v := by
  have hm : ⟪x,t • x - v⟫ = ⟪x,v⟫ := by
    rw [inner_sub_right,real_inner_smul_right,h]
    ring
  refine Prod.ext rfl (Prod.ext hm ?_)
  change ⟪t • x - v,t • x - v⟫ = ⟪v,v⟫
  rw [inner_sub_left,real_inner_smul_left,hm,inner_sub_right,
    real_inner_smul_right,real_inner_comm x v]
  ring

theorem rows_flipped (ho : Sundman.ordinary P) (hu : Uniform P V) :
    rows P (flipped P V) = rows P V := by
  have ha : a P ≠ 0 := ((ordinary_edges P).mp ho).1
  have hn : ⟪a P,a P⟫ ≠ 0 := by rw [real_inner_self_eq_norm_sq];positivity
  have hh := div_mul_cancel₀ (2*⟪a P,a V⟫) hn
  simp only [Uniform,rows,data,Prod.mk.injEq] at hu
  rw [rows,flipped,edge_a,edge_b,edge_c]
  refine Prod.ext (same_data hh) (Prod.ext (same_data ?_) (same_data ?_))
  · rw [←hu.1.1,←hu.1.2.1]
    exact hh
  rw [←hu.2.1,←hu.2.2.1,←hu.1.1,←hu.1.2.1]
  exact hh

/-- On a permanently equilateral record the only possible ambiguity in
initial data is this explicit sign change. -/
theorem alternatives (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q)
    (hu : Uniform P V) (hr : rows P V = rows Q W) :
    Equivalent P V Q W ∨ Equivalent P (flipped P V) Q W := by
  by_cases he : skew P V = skew Q W
  · exact Or.inl (criterion.mpr ⟨hr,he⟩)
  have hf := rows_flipped ho hu
  refine Or.inr (criterion.mpr ⟨hf.trans hr,?_⟩)
  have hv : Uniform Q W := by unfold Uniform at *;rwa [←hr]
  have hg := rows_flipped hp hv
  have hz : skew P V ≠ 0 := by
    intro hn
    have hq : skew Q W ≠ 0 := fun e => he (hn.trans e.symm)
    have hj := two hr hg.symm
    rw [skew_flipped,hn] at hj
    rcases hj with h|h|h <;> exact hq (by linarith)
  have hj := two hf hr
  rw [skew_flipped] at hj ⊢
  exact (hj.resolve_left (fun h => hz (by linarith))).resolve_left he

/-- The unmeasured orientation is the only exception to identification. -/
theorem resolution (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q) :
    Observations 5 f g ↔ Together P V Q W D F f g ∨
      ((∀ t ∈ D, Equilateral (f t)) ∧ Equivalent P (flipped P V) Q W) := by
  rw [five H K ho hp,←inputs H K ho hp,together_iff H K ho hp,←uniform_iff H ho]
  constructor
  · rintro ⟨hr,hd|hu⟩
    · exact Or.inl (criterion.mpr ⟨hr,hd⟩)
    exact (alternatives ho hp hu hr).imp_right (And.intro hu)
  rintro (h|⟨hu,h⟩)
  · obtain ⟨hr,hd⟩ := criterion.mp h
    exact ⟨hr,Or.inl hd⟩
  exact ⟨(rows_flipped ho hu).symm.trans (criterion.mp h).1,Or.inr hu⟩

/-- This is an actual second solution whenever the skew is nonzero, for
every mass list, with exactly the original maximal time interval. -/
theorem partner (H : MaximalFlight M P V D f) (ho : Sundman.ordinary P)
    (hu : Uniform P V) (hs : skew P V ≠ 0) :
    ∃ g, MaximalFlight M P (flipped P V) D g ∧ History D D f g ∧
      ¬Together P V P (flipped P V) D D f g := by
  obtain ⟨F,g,K⟩ := spatial M P (flipped P V) ho
  have hh := (inputs H K ho ho).mp ⟨(rows_flipped ho hu).symm,Or.inr hu⟩
  obtain rfl := hh.1
  refine ⟨g,K,hh,?_⟩
  intro h
  have he := (criterion.mp ((together_iff H K ho ho).mp h)).2
  rw [skew_flipped] at he
  exact hs (by linarith)

/-- Necessary and sufficient condition on the input, free of trajectories. -/
theorem ambiguous_iff (H : MaximalFlight M P V D f) (ho : Sundman.ordinary P) :
    (∃ Q W F g, MaximalFlight M Q W F g ∧ Sundman.ordinary Q ∧
      History D F f g ∧ ¬Together P V Q W D F f g) ↔ Uniform P V ∧ skew P V ≠ 0 := by
  constructor
  · rintro ⟨Q,W,F,g,K,hp,hh,ht⟩
    obtain ⟨hr,hk⟩ := (inputs H K ho hp).mpr hh
    have he : ¬Equivalent P V Q W := mt (together_iff H K ho hp).mpr ht
    have hn := fun h => he (criterion.mpr ⟨hr,h⟩)
    have hu := hk.resolve_left hn
    have hd := ((criterion.mp ((alternatives ho hp hu hr).resolve_left he))).2
    rw [skew_flipped] at hd
    exact ⟨hu,fun hz => hn (by linarith)⟩
  rintro ⟨hu,hs⟩
  obtain ⟨g,K,hh,ht⟩ := partner H ho hu hs
  exact ⟨P,flipped P V,D,g,K,ho,hh,ht⟩

end ThreeBody.Space.Congruence
