module

public import ThreeBody.SpaceRarityAtPrime

/-! # Exact degree over the rationals from a prime-period certificate -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

open IsLocalRing
namespace Place

open Polynomial Function

lemma lower {V : ValuationSubring ℝ} {p : ℕ} (hp : Nat.Prime p)
    [CharP (Fiber V) p] (u : V) {f : ℚ[X]} (hf : f≠0) (h : aeval (u:ℝ) f=0) :
    minimalPeriod (fun x : Fiber V => x^p) (residue V u) ≤ f.natDegree := by
  let : Fact p.Prime := ⟨hp⟩
  let : ExpChar (Fiber V) p := ExpChar.prime hp
  obtain ⟨a,⟨j,hj,hj₁⟩,ha,hz⟩ := reduce hf h
  suffices minimalPeriod (frobenius (Fiber V) p) (residue V u)≤f.natDegree from this
  refine period_bound _ _ (fun i => residue V (a i)) ?_ ⟨j,hj,?_⟩ hz
  · intro i hi
    obtain ⟨q,hq⟩ := ha i hi
    obtain ⟨n,_,hn⟩ := finite (p:=p) (a i) hq
    rw [hn,map_natCast]
  rw [hj₁,map_one]
  exact one_ne_zero

namespace Strip

def poly : Row → ℚ[X]
  | [] => 0
  | a::l => C (a:ℚ)+Polynomial.X*poly l

lemma poly_value (x : ℝ) (l : Row) : aeval x (poly l)=evaluate x l := by
  induction l with
  | nil => rw [poly,map_zero,evaluate]
  | cons a l h =>
    rw [poly,map_add,map_mul,aeval_X,h,aeval_C,evaluate,map_intCast]

lemma poly_bound (l : Row) : (poly l).natDegree≤l.length-1 := by
  induction l with
  | nil => simp [poly]
  | cons a l h =>
    rw [poly,List.length_cons,Nat.add_sub_cancel]
    apply (natDegree_add_le _ _).trans
    rw [natDegree_C,max_eq_right (Nat.zero_le _)]
    by_cases h₀ : poly l=0
    · simp [h₀]
    rw [natDegree_X_mul h₀]
    have hn : l≠[] := fun he => h₀ (by rw [he,poly])
    have : 0<l.length := List.length_pos_of_ne_nil hn
    omega

theorem exact_degree {l : Row} {p : ℕ} (hp : Nat.Prime p)
    (hlead : ¬(p:ℤ)∣leading l) (hc : l.headD 0≠0)
    (horbit : ∀ {L : Type} [Field L] [CharP L p], ∀ x : L,
      evaluate x l=0 → minimalPeriod (fun y : L => y^p) x=l.length-1)
    {s : ℝ} (h : evaluate s l=0) :
    IsAlgebraic ℚ s ∧ (minpoly ℚ s).natDegree=l.length-1 := by
  have hf : poly l≠0 := by
    intro hz
    have ha := poly_value 0 l
    rw [hz,map_zero] at ha
    cases l with
    | nil => exact hc rfl
    | cons a l =>
      simp only [evaluate,zero_mul,add_zero] at ha
      exact hc (by simpa using ha.symm)
  have he := (poly_value s l).trans h
  have halg : IsAlgebraic ℚ s := ⟨_,hf,he⟩
  refine ⟨halg,le_antisymm ((natDegree_le_of_dvd (minpoly.dvd ℚ s he) hf).trans
    (poly_bound _)) ?_⟩
  obtain ⟨V,hV⟩ := exists_above hp
  let u : V := ⟨s,integral V h hlead⟩
  have hl := lower hp u (minpoly.ne_zero halg.isIntegral) (minpoly.aeval ℚ s)
  rw [horbit _ (root_lift (u:=u) h)] at hl
  exact hl

end Strip
end Place

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
