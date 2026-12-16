module

public import ThreeBody.SpaceRarityRatio
public import ThreeBody.SpaceRarityNineteen
public import ThreeBody.SpaceRarityTwenty
public import ThreeBody.SpaceFlyoutCoulombImpactKnownNineteen

/-! # Rational exclusions for the two exact order witnesses -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

open Place

variable {M : Masses} {q : ℚ}

lemma offset_cast (h : ratio M=q) : offset M=((11/q:ℚ):ℝ) := by
  have ho := offset_pos M
  have hq : (q:ℝ)≠0 := by rw [←h,ratio_eq]; positivity
  rw [Rat.cast_div,Rat.cast_ofNat,eq_div_iff hq,←h,ratio_eq]
  field_simp

/-- A prime for each of the two exceptional possibilities. The integral split
invariant need only satisfy the corresponding congruence. -/
theorem no_rational_nineteen (h : price M 19)
    (hc : Class 19 7 (curvature (heaviest M))) :
    ∀ q : ℚ, ratio (heaviest M)≠q := by
  obtain ⟨hk,t,u,e⟩ := rise h
  intro q hq
  apply (Source.of_motion hk (offset_pos _) u e).exclude (offset_cast hq) hc (by decide +kernel)
  intro K _ _
  simpa only [Nat.cast_ofNat] using Nineteen.excludes (K:=K)

theorem no_rational_twenty (h : price M 20)
    (hc : Class 107 94 (curvature (heaviest M))) :
    ∀ q : ℚ, ratio (heaviest M)≠q := by
  obtain ⟨hk,t,u,e⟩ := rest h
  intro q hq
  apply (Source.of_quiet hk (offset_pos _) u e).exclude (offset_cast hq) hc (by decide +kernel)
  intro K _ _
  simpa only [Nat.cast_ofNat] using Twenty.excludes (K:=K)

theorem short (h : ratio (heaviest M)=q)
    (h₁ : Class 19 7 (curvature (heaviest M)))
    (h₂ : Class 107 94 (curvature (heaviest M))) :
    price M 16 ∨ price M 18 := by
  rcases mass_list M with j|j|j|j
  · exact .inl j
  · exact .inr j
  · exact (no_rational_nineteen j h₁ q h).elim
  exact (no_rational_twenty j h₂ q h).elim

lemma standard_classes {k : ℝ} (hk : k=2743/324) :
    Class 19 7 k ∧ Class 107 94 k := by
  have h : k*(324:ℕ)=(2743:ℕ) := by norm_num [hk]
  exact ⟨⟨2743,324,h,by decide +kernel,by decide +kernel⟩,
    ⟨2743,324,h,by decide +kernel,by decide +kernel⟩⟩

/-- For the split 41:59, a rational third mass in the same units can never
require order 19 or 20 when it is the largest. This is invariant under a
common real rescaling of all three masses. -/
theorem rational_split (h : ratio (heaviest M)=q)
    (hc : curvature (heaviest M)=2743/324) : price M 16 ∨ price M 18 :=
  short h (standard_classes hc).1 (standard_classes hc).2

theorem rational_third (hs : 59*M.m₂=41*M.m₃) (hm : max M.m₂ M.m₃≤M.m₁)
    (hq : ratio M=q) : price M 16 ∨ price M 18 := by
  have hh : heaviest M=M := by rw [heaviest,ite_eq_left (max_le_iff.mp hm)]
  exact rational_split (q:=q) (hh.symm ▸ hq : ratio (heaviest M)=q)
    (by rw [hh,shares hs])

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
