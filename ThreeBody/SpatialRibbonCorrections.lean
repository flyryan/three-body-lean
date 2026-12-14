module

public import ThreeBody.SpatialRibbonPartial

/-! # Adaptive recovery with erasures and unknown outliers -/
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

/-- Correct partial observations at a new precision. Only selected slots
affect the result. Missing indices can contain any rational placeholder. -/
def correct (s : Finset Index) (n : ℕ) (p : ℚ) (f v : Index → ℚ) : ℚ :=
  let a := Vector.ofFn (adjust p f v)
  selectAt s (depth n) (fun i => a[i.val])

theorem correct_ok {q : Sample} (ok : certified ws = true)
    (ha : |a| ≤ 2) (hu : Actual a u) (hm : 2*k+2 ≤ s.card)
    (hρ : 0 ≤ ρ) (hf : Fits s k ρ (fun i => (f i:ℝ)) u)
    (hp : |(p:ℝ)-a| ≤ Sec.Refine.radius n ρ)
    (hq : q.accept (clip p) (precision n) = true) :
    |(correct s n p f q.read:ℝ)-a| ≤ Sec.Refine.radius (n+21) ρ := by
  obtain ⟨v,hv,_⟩ := actual_values ok (clip_range p)
  have hc := Measurements.sensitive hu hv true_settings ok ha (clip_range p)
  rw [←cast_half] at hc
  have ht := step_price n hρ
  have hd : 0 ≤ ρ+bit (precision n)+(1/10^14)*(Sec.Refine.radius n ρ/2) := by
    unfold Sec.Refine.radius bit
    positivity
  unfold correct
  refine (selectAt_ok ha hd hm ?_ _).trans ht
  obtain ⟨bad,hb,h⟩ := hf
  refine ⟨bad,hb,fun i hi hj => ?_⟩
  simp only [Vector.getElem_ofFn,Fin.eta]
  rw [←show 2*(a/2) = a by ring] at hp
  exact adjust_ok (half_unit ha) hp hc (h i hi hj) (q.close ok (clip_range p) hv hq i)

/-- Recheck each step using its own physical launch and error budget. -/
def partialRun (s : Finset Index) (f : Index → ℚ) : ℕ → ℚ → List Sample → Option ℚ
  | _, p, [] => some p
  | n, p, q::qs =>
    if q.accept (clip p) (precision n) then
      partialRun s f (n+21) (correct s n p f q.read) qs
    else none

theorem partial_ok {qs : List Sample} {z : ℚ} (ok : certified ws = true)
    (ha : |a| ≤ 2) (hu : Actual a u) (hm : 2*k+2 ≤ s.card)
    (hρ : 0 ≤ ρ) (hf : Fits s k ρ (fun i => (f i:ℝ)) u)
    (hp : |(p:ℝ)-a| ≤ Sec.Refine.radius n ρ)
    (hs : partialRun s f n p qs = some z) :
    |(z:ℝ)-a| ≤ Sec.Refine.radius (n+21*qs.length) ρ := by
  induction qs generalizing n p with
  | nil =>
    simp only [partialRun,Option.some.injEq] at hs
    subst z
    simpa using hp
  | cons q qs ih =>
    rw [partialRun] at hs
    split at hs
    · rename_i ht
      rw [List.length_cons,show n+21*(qs.length+1)=n+21+21*qs.length by omega]
      exact ih (correct_ok ok ha hu hm hρ hf hp ht) hs
    contradiction

/-- For the same sharp count as exact identifiability, each successful
correction gains 21 bits up to the measurement error term. -/
theorem arbitrary_precision {qs : List Sample} {z : ℚ} (ok : certified ws = true)
    (ha : |a| ≤ 2) (hu : Actual a u) (hm : 2*k+2 ≤ s.card)
    (hρ : 0 ≤ ρ) (hf : Fits s k ρ (fun i => (f i:ℝ)) u)
    (hs : partialRun s f 60 (mixed s f) qs = some z) :
    |(z:ℝ)-a| ≤ 1/2^(60+21*qs.length) + 75012032*ρ :=
  partial_ok ok ha hu hm hρ hf (start_partial ok ha hu hm hρ hf) hs

end Calibrate

end ThreeBody.Space.Newton.Ribbon.SevenRun
