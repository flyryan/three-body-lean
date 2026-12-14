module

public import ThreeBody.SpatialRibbonReference

/-! # A finite list of adaptively checked corrections -/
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

lemma clip_range (p : ℚ) : |(clip p:ℝ)| ≤ 2 := by
  unfold clip
  push_cast
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

lemma cast_half (p : ℚ) : ((half p:ℚ):ℝ) = (clip p:ℝ)/2 := by
  simp only [half,Rat.cast_div,Rat.cast_ofNat]

lemma begin_ok (ok : certified ws = true) (ha : |a| ≤ 2) (hu : Actual a u)
    (hm : mode.supports s) (hρ : 0 ≤ ρ) (hr : ∀ i ∈ s, |(f i:ℝ)-u i| ≤ ρ) :
    |(mode.result 72 f:ℝ)-a| ≤ Sec.Refine.radius 60 ρ := by
  obtain ⟨_,_,_,_,_,ht,rfl⟩ := signaled ok ha hu
  have he := Sec.Refine.initial hm (half_unit ha) hρ ht.estimates hr
  rw [show 2*(a/2) = a by ring] at he
  unfold Sec.Refine.radius bit
  linarith only [he,hρ]

/-- One reference sample, checked at exactly the newly computed launch. -/
theorem advance {q : Sample} (ok : certified ws = true) (ha : |a| ≤ 2) (hu : Actual a u)
    (hm : mode.supports s) (hρ : 0 ≤ ρ) (hr : ∀ i ∈ s, |(f i:ℝ)-u i| ≤ ρ)
    (hp : |(p:ℝ)-a| ≤ Sec.Refine.radius k ρ)
    (hq : q.accept (clip p) (precision k) = true) :
    |((Sec.Refine.next mode k p f q.read:ℚ):ℝ)-a| ≤ Sec.Refine.radius (k+21) ρ := by
  obtain ⟨v,hv,_⟩ := actual_values ok (clip_range p)
  have hc := Measurements.sensitive hu hv true_settings ok ha (clip_range p)
  rw [←cast_half] at hc
  have he := next_ok hm (half_unit ha) hρ hr
    (by rw [show 2*(a/2) = a by ring]; exact hp : |(p:ℝ)-2*(a/2)| ≤ Sec.Refine.radius k ρ) hc
    (f':=q.read) (fun i _ => q.close ok (clip_range p) hv hq i)
  rwa [show 2*(a/2) = a by ring] at he

/-- A finite list of samples suffices. No answer at an unqueried
multiplier or unrequested precision is assumed. -/
def sequence (mode : Mode) (f : Index → ℚ) : ℕ → ℚ → List Sample → Option ℚ
  | _, p, [] => some p
  | k, p, q::qs =>
    if q.accept (clip p) (precision k) then
      sequence mode f (k+21) (Sec.Refine.next mode k p f q.read) qs
    else none

theorem sequence_ok {qs : List Sample} {z : ℚ} (ok : certified ws = true)
    (ha : |a| ≤ 2) (hu : Actual a u) (hm : mode.supports s) (hρ : 0 ≤ ρ)
    (hr : ∀ i ∈ s, |(f i:ℝ)-u i| ≤ ρ) (hp : |(p:ℝ)-a| ≤ Sec.Refine.radius k ρ)
    (hs : sequence mode f k p qs = some z) :
    |(z:ℝ)-a| ≤ Sec.Refine.radius (k+21*qs.length) ρ := by
  induction qs generalizing k p with
  | nil =>
    simp only [sequence,Option.some.injEq] at hs
    subst z
    simpa using hp
  | cons q qs ih =>
    rw [sequence] at hs
    split at hs
    · rename_i ht
      rw [List.length_cons,show k+21*(qs.length+1)=k+21+21*qs.length by omega]
      exact ih (advance ok ha hu hm hρ hr hp ht) hs
    contradiction

end Calibrate

end ThreeBody.Space.Newton.Ribbon.SevenRun
