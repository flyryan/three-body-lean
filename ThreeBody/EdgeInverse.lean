module

public import ThreeBody.EdgeSupport
public import ThreeBody.ClosedRelease

/-! # Injectivity up to and including the collinear release boundary -/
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

namespace Edge
open Metric Topology
variable {ι : Type*} {L : Filter ι} {s u : Triple} {X : Domain E M h}

open Hill
variable [ProperSpace E] {A C : Axes E}

theorem ordinary_history (hh : 0 < h) (hk : 0 < k)
    (x : graph A M h) (y : graph C M k)
    (hp : Hill.positive (finish x)) (he : finish x = finish y) :
    (duration y < duration x → h < k) ∧
    (duration y = duration x → source x = source y ∧ h = k) := by
  obtain ⟨F,hf⟩ := M.exists_euler
  obtain ⟨hx,⟨D⟩⟩ := realized_limit (T := duration x) (s := source x) (u := finish x) hh x.property
  obtain ⟨hy,⟨G⟩⟩ := realized_limit (T := duration y) (s := source y) (u := finish y) hk y.property
  obtain ⟨p,R,hp₀,ht,_,H,hp',hep⟩ := D.supported hf hp
  obtain ⟨q,B,hq₀,hs,_,K,hq',heq⟩ := G.supported hf (he ▸ hp)
  have hm : Brake.Match (columns F p) (duration x) (columns F q) (duration y) := by
    have hd : SameDistances (p (duration x)).1 (q (duration y)).1 :=
      distances_eq.mp (ht.trans (he.trans hs.symm))
    exact hd.matching (q := fun t => (p t).1) (p := fun t => (q t).1) F
      (fun t => (p t).2) (fun t => (q t).2)
  constructor
  · intro hlt
    have h := H.energy_lt K hp' hq' hm hlt
    rw [hep,heq] at h
    exact neg_lt_neg_iff.mp h
  intro htime
  change Brake.Support F.frame (duration y) _ _ at K
  rw [htime] at K hm
  have hl := H.lengths K hp' hq' hm
  have hd := distances_of_columns F (p 0).1 (q 0).1 hl
  have hi := distances_eq.mpr hd
  simp only [hp₀,hq₀,hx,hy] at hi
  refine ⟨hi,?_⟩
  have h₁ := D.ordinary_start.2
  have h₂ := G.ordinary_start.2
  change Hill.potential M (distances _) = _ at h₁ h₂
  rw [hx] at h₁
  rw [hy] at h₂
  exact h₁.symm.trans ((congrArg (Hill.potential M) hi).trans h₂)

theorem finish_embedding (A : Axes E) (M : Masses) (hh : 0 < h) :
    IsClosedEmbedding (finish : graph A M h → Triple) := by
  refine .of_continuous_injective_isClosedMap (finish_cont A M h) ?_
    (finish_proper A M hh).isClosedMap
  intro x y he
  apply (source_embedding A M hh).injective
  by_cases hp : Hill.positive (finish x)
  · have h₁ := ordinary_history hh hh x y hp he
    have h₂ := ordinary_history hh hh y x (he ▸ hp) he.symm
    exact (h₁.2 (le_antisymm (le_of_not_gt fun h => lt_irrefl _ (h₂.1 h))
      (le_of_not_gt fun h => lt_irrefl _ (h₁.1 h)))).1
  obtain ⟨X,hX⟩ := all_singular A M hh (final_line x) hp
  exact (old_finish x hX.symm).trans (old_finish y (he.symm.trans hX.symm)).symm

end Edge

end ThreeBody.Release
