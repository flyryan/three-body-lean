module

public import ThreeBody.SignalWindow

/-! # Continuity of time to first alignment for arbitrary zero-spin initial velocities -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {Z : State E} [CompleteSpace E]

def stillSet (M : Masses) : Set (State E) := {y | NoSpin M y.1 y.2}

theorem HitsLine.window_near (H : HitsLine M Z) (hn : NoSpin M Z.1 Z.2)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ u : ℝ, 0 < u ∧ u < untilLine M Z ∧ untilLine M Z < u+δ ∧
      ∀ᶠ Y in 𝓝[stillSet M] Z, HitsLine M Y ∧ u < untilLine M Y ∧ untilLine M Y < u+δ := by
  obtain ⟨u,hu,z,he,G,hg⟩ := H.signal hn δ
  obtain ⟨_,ht,ht'⟩ := signal_window hn G he hu hd hg
  refine ⟨u,hu,ht,ht',?_⟩
  have ht := tracking hu.le G _ (urgency_near (G u (right_mem_Icc.mpr hu.le)).1 hg)
  rw [he] at ht
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with Y hY hm
  obtain ⟨p,hp,hP,ha⟩ := hY
  exact signal_window hm hP hp hu hd ha

theorem HitsLine.near (H : HitsLine M Z) (hn : NoSpin M Z.1 Z.2) :
    ∀ᶠ Y in 𝓝[stillSet M] Z, HitsLine M Y := by
  obtain ⟨_,_,_,_,h⟩ := H.window_near hn one_pos
  exact h.mono fun _ h => h.1

theorem HitsLine.time_continuous (H : HitsLine M Z) (hn : NoSpin M Z.1 Z.2) :
    ContinuousWithinAt (untilLine M) (stillSet M) Z := by
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  obtain ⟨u,_,h₁,h₂,h⟩ := H.window_near hn hd
  filter_upwards [h] with Y hY
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [h₁,h₂,hY.2.1,hY.2.2]

theorem Forever.near (H : Forever M Z) (b : ℝ) :
    ∀ᶠ Y in 𝓝 Z, HitsLine M Y → b < untilLine M Y := by
  obtain ⟨q,v,rfl,G⟩ := H
  obtain ⟨s,hs⟩ := exists_gt (max b 0)
  have h₀ := (le_max_right _ _).trans_lt hs
  have hi := lt_add_one s
  have h := tracking h₀.le (to_piece (G _ (h₀.trans hi)) hi) (fun _ => True)
    (Eventually.of_forall fun _ => trivial)
  filter_upwards [h] with Y hY K
  obtain ⟨z,he,L,_⟩ := hY
  exact ((le_max_left _ _).trans_lt hs).trans (K.later ⟨h₀,z,he,L⟩)

end ThreeBody.Release
