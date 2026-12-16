module

public import ThreeBody.SpaceRarityNormalize

/-! # Reduction at a place where the leading coefficient is a unit -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

open IsLocalRing

namespace Place.Strip

lemma append {S : Type} [CommRing S] (x : S) (a b : Row) :
    evaluate x (a++b)=evaluate x a+x^a.length*evaluate x b := by
  induction a with
  | nil => simp [evaluate]
  | cons c l h =>
    rw [List.cons_append,evaluate,h,List.length_cons,pow_succ,evaluate]
    ring

lemma reverse {x : ℝ} (hx : x≠0) (a : Row) :
    evaluate x⁻¹ a.reverse*x=x⁻¹^(a.length)*evaluate x a*x^2 := by
  induction a with
  | nil => simp [evaluate]
  | cons c l h =>
    rw [List.reverse_cons,append,List.length_reverse,List.length_cons,evaluate,evaluate,
      evaluate,mul_zero,add_zero,pow_succ]
    rw [add_mul,h]
    field_simp
    ring

def leading (l : Row) := l.reverse.headD 0

lemma initial {S : Type} [CommRing S] (l : Row) : evaluate (0:S) l.reverse=(leading l:S) := by
  unfold leading
  cases l.reverse <;> simp [evaluate]

lemma root_lift {V : ValuationSubring ℝ} {l : Row} {u : V}
    (h : evaluate (u:ℝ) l=0) : evaluate (residue V u) l=0 := by
  rw [←map_evaluate]
  apply vanishes
  change V.toSubring.subtype _=0
  rw [map_evaluate]
  exact h

theorem integral {p : ℕ} (V : ValuationSubring ℝ) [CharP (Fiber V) p]
    {x : ℝ} {a : Row} (h : evaluate x a=0) (hlead : ¬(p:ℤ)∣leading a) : x∈V := by
  by_contra hu
  have hx : x≠0 := by rintro rfl; exact hu (zero_mem _)
  obtain ⟨u,h₁,h₂⟩ := invert hu
  have hz : evaluate (u:ℝ) a.reverse=0 := by
    rw [h₁]
    have hr := reverse hx a
    rw [h,mul_zero,zero_mul] at hr
    exact (mul_eq_zero.mp hr).resolve_right hx
  have hv := root_lift hz
  rw [h₂,initial] at hv
  exact hlead ((CharP.intCast_eq_zero_iff (Fiber V) p _).mp hv)

end Place.Strip

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
