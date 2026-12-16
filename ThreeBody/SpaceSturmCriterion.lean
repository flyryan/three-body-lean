module

public import ThreeBody.SpaceSturmRank

/-! # The computed cutoff equals the real root criterion -/
@[expose] public section
open Set Filter Polynomial SignType
open scoped Topology
namespace ThreeBody.Space.RootSigns

open ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Classify
open Residue
variable {p : Row} {x k r : ℝ} {z : Data p}

variable {P : Panel p} {S : Finset ℝ}

theorem rank_ok (h : P.Good S) (hz : ∀ x∈S, Fits z k r x) (n : ℕ) :
    rank P z ≤ n ↔ 16≤n ∧ (20≤n ∨
      ∀ x∈S, ¬(n≤17 ∨ Locator.residual k r x=0 ∨ (n=18 ∧ Locator.Mobile k r x))) := by
  dsimp only [rank]
  split
  · rename_i hs
    obtain ⟨y,hy⟩ := h.any.mp hs
    split
    · rename_i hh
      obtain ⟨x,hx,h₀⟩ := (still_pass h hz).mp hh
      constructor
      · exact fun hn => ⟨by omega,Or.inl hn⟩
      rintro ⟨_,hn|he⟩
      · exact hn
      exact (he x hx (.inr (.inl h₀))).elim
    rename_i hh
    have hr : ∀ x∈S, Locator.residual k r x≠0 := by
      intro x hx he
      exact hh ((still_pass h hz).mpr ⟨x,hx,he⟩)
    split
    · rename_i hm
      obtain ⟨x,hx,hu⟩ := (swing_pass h hz).mp hm
      constructor
      · intro hn
        refine ⟨by omega,.inr ?_⟩
        rintro t ht (ha|hb|⟨ha,_⟩)
        · omega
        · exact hr t ht hb
        omega
      rintro ⟨_,hn|he⟩
      · omega
      by_contra! hf
      exact he x hx (or_iff_not_imp_left.mpr fun _ => .inr ⟨by omega,hu⟩)
    rename_i hm
    constructor
    · intro hn
      refine ⟨by omega,.inr ?_⟩
      rintro t ht (ha|hb|⟨_,hc⟩)
      · omega
      · exact hr t ht hb
      exact hm ((swing_pass h hz).mpr ⟨t,ht,hc⟩)
    rintro ⟨_,hn|he⟩
    · omega
    exact le_of_not_gt fun hf => he y hy (.inl (by omega))
  rename_i he
  exact ⟨fun hn => ⟨hn,.inr fun x hx => (he (h.any.mpr ⟨x,hx⟩)).elim⟩,fun hn => hn.1⟩

theorem level_ok (k r : ℚ) (hr : 0<(r:ℝ)) (n : ℕ) :
    level k r ≤ n ↔ 16≤n ∧ (20≤n ∨
      ∀ x∈Locator.candidates k r, ¬Locator.barrierTest n k r x) := by
  unfold level
  split
  · rename_i hk
    have hk' : 1<(k:ℝ) := by exact_mod_cast hk
    have hk₀ : 0<(k:ℝ) := lt_trans zero_lt_one hk'
    obtain ⟨S,h,hm⟩ := (Panel.start_ok (base k r)).sweep_ok (first (data (base k r) k r))
    have hz := fun x (hx : x∈S) => data_ok ((hm x).mp hx).1 k r
    rw [rank_ok h hz]
    refine and_congr_right fun _ => or_congr_right ?_
    apply forall_congr'
    intro x
    rw [hm]
    by_cases hx : x∈Row.zeros (base k r)
    · have hc : x∈Locator.candidates k r := by rwa [←base_roots]
      rw [(data_ok hx k r).first_iff hk₀ hr hc]
      simp only [hx,true_and,hc,true_implies,Locator.barrierTest,hk']
      tauto
    have hc : x∉Locator.candidates k r := by rwa [←base_roots]
    simp [hx,hc]
  rename_i hk
  have hk' : ¬1<(k:ℝ) := by exact_mod_cast hk
  simp [Locator.barrierTest,hk']

end Classify

end ThreeBody.Space.RootSigns
