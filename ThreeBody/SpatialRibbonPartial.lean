module

public import ThreeBody.SpatialRibbonReconstruct
public import ThreeBody.SpatialRibbonMixed

/-! # Using the full error and erasure allowance at any precision -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Newton.Ribbon.SevenRun
open ThreeBody.Release

variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {x l t y : ℝ} {r : ℚ} {m n : ℕ} {ws : List Piece}

open Recover
open Sec.Refine
namespace Calibrate

variable {a b ρ : ℝ} {u v : Index → ℝ} {p : ℚ} {f g : Index → ℚ}
  {s : Finset Index} {mode : Mode} {k N : ℕ}

variable {d : ℝ}

/-- A partial list of labels, with arbitrary unknown wrong slots. Evaluate
only the selected entries when voting, at the requested depth. -/
def selectAt (s : Finset Index) (N : ℕ) (f : Index → ℚ) : ℚ :=
  vote s fun i => vote s (twoN N f i)

theorem selectAt_ok (ha : |a| ≤ 2) (hd : 0 ≤ d) (hm : 2*k+2 ≤ s.card)
    (h : Fits s k d (fun i => (f i:ℝ)) (centers (a/2))) (N : ℕ) :
    |(selectAt s N f:ℝ) - a| ≤ 2/2^N + 75012000*d := by
  obtain ⟨bad,hb,hf⟩ := h
  let good := s \ bad
  have hg : good ⊆ s := Finset.sdiff_subset
  have hc : s.card - bad.card ≤ good.card := Finset.le_card_sdiff _ _
  have hs : s.card < good.card + s.card / 2 := by omega
  have hu : s.card / 2 < good.card := by omega
  have hx (i) (hi : i ∈ good) : |(f i:ℝ) - centers (a/2) i| ≤ d :=
    hf _ (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < good.card by omega)
  have he : 0 ≤ (2:ℝ)/2^N + 75012000*d := by positivity
  have rowGood (j) (hj : j ∈ good) :
      |(vote s (twoN N f j):ℝ) - a| ≤ 2/2^N + 75012000*d := by
    apply vote_secure ha he hg hj hs hu
    · simp only [twoN,ite_true,Rat.cast_ofNat]
      linarith only [he,(abs_le.mp ha).2]
    intro u hgu hne
    have H := estimate N hne.symm (half_unit ha) (hx j hj) (hx u hgu)
    rwa [show 2*(a/2)=a by ring] at H
  apply vote_secure ha he hg hi hs hu
  · linarith only [(abs_le.mp (rowGood i hi)).1]
  exact fun j hj _ => rowGood j hj

theorem start_partial (ok : certified ws = true) (ha : |a| ≤ 2) (hu : Actual a u)
    (hm : 2*k+2 ≤ s.card) (hρ : 0 ≤ ρ) (hf : Fits s k ρ (fun i => (f i:ℝ)) u) :
    |(mixed s f:ℝ)-a| ≤ Sec.Refine.radius 60 ρ := by
  obtain ⟨_,_,_,_,_,ht,rfl⟩ := signaled ok ha hu
  have he := ht.mixed_bound ha hm hf
  unfold Sec.Refine.radius bit
  linarith only [he,hρ]

end Calibrate

end ThreeBody.Space.Newton.Ribbon.SevenRun
