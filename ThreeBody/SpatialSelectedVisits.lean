module

public import ThreeBody.SpatialDurationBounds

/-! # Total time by pair or by an earlier stopping time -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Extended
open Enclosures.TestFlight (problem)

open MeasureTheory

variable {F : ℝ → Triple3} {s e : ℝ} {ms : List Report} {ws : Fin ms.length → Surface.Ports}
  {arr τ dep : Fin ms.length → ℝ}

noncomputable def pieces {n : ℕ} (a d : Fin n → ℝ) (K : Finset (Fin n)) :=
  ⋃ i ∈ K, Ioo (a i) (d i)

theorem measure_pieces (hp : Surface.Profile F s e ms ws arr τ dep)
    (K : Finset (Fin ms.length)) :
    volume.real (pieces arr dep K) = ∑ i ∈ K, (dep i - arr i) := by
  have hf : ∀ i ∈ K, volume (Ioo (arr i) (dep i)) ≠ ⊤ := by
    intro i _
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hd : (K : Set (Fin ms.length)).PairwiseDisjoint (fun i => Ioo (arr i) (dep i)) :=
    fun _ _ _ _ hne => separate hp hne
  rw [pieces,measureReal_biUnion_finset hd (fun _ _ => measurableSet_Ioo) hf]
  exact Finset.sum_congr rfl (fun i _ => Real.volume_real_Ioo_of_le (hp.span i).le)

/-- The physical times when a specified pair is in the open band.
Both endpoints of the observation window are included in the test. -/
def band (F : ℝ → Triple3) (s e : ℝ) (p : Pair) :=
  {x | x ∈ Icc s e ∧ distance F p x < 3/5}

theorem band_eq (hp : Surface.Profile F s e ms ws arr τ dep) (p : Pair) :
    band F s e p = pieces arr dep (indices ms p) := by
  ext x
  constructor
  · rintro ⟨hx,hd⟩
    obtain ⟨i,hq,hi⟩ := (hp.inside x hx p).mp hd
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq.symm⟩,hi⟩
  intro hx
  obtain ⟨i,hm,hi⟩ := mem_iUnion₂.mp hx
  have hh : x ∈ Icc s e :=
    ⟨((hp.times i).1.trans hi.1).le,(hi.2.trans (hp.times i).2.2.2).le⟩
  exact ⟨hh,(hp.inside x hh p).mpr ⟨i,(Finset.mem_filter.mp hm).2.symm,hi⟩⟩

/-- A group of whole visits separated from the rest at time T. -/
def EndsBy {n : ℕ} (w : Fin n → Surface.Ports) (K : Finset (Fin n)) (T : ℚ) :=
  ∀ i, (i ∈ K → (w i).d ≤ T) ∧ (i ∉ K → T ≤ (w i).a)

theorem until_eq (hp : Surface.Profile F s e ms ws arr τ dep)
    {K : Finset (Fin ms.length)} {T : ℚ} (ht : (T:ℝ) ≤ e) (hc : EndsBy ws K T) :
    CloseTimes F s T = pieces arr dep K := by
  ext x
  constructor
  · rintro ⟨hx,p,hd⟩
    obtain ⟨i,_,hi⟩ := (hp.inside x ⟨hx.1.le,hx.2.le.trans ht⟩ p).mp hd
    have hk : i ∈ K := by
      by_contra hn
      have ha := (Rat.cast_le (K := ℝ)).mpr ((hc i).2 hn)
      exact hx.2.not_ge (ha.trans ((hp.entries i).1.trans hi.1).le)
    exact mem_iUnion₂.mpr ⟨i,hk,hi⟩
  intro hx
  obtain ⟨i,hm,hi⟩ := mem_iUnion₂.mp hx
  have hr := (Rat.cast_le (K := ℝ)).mpr ((hc i).1 hm)
  have ht' := (hi.2.trans (hp.exits i).2).trans_le hr
  have hl := (hp.times i).1.trans hi.1
  exact ⟨⟨hl,ht'⟩,(ms.get i).label,
    (hp.inside x ⟨hl.le,ht'.le.trans ht⟩ _).mpr ⟨i,rfl,hi⟩⟩

end Newton.Extended

end ThreeBody.Space
