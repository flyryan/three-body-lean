module

public import ThreeBody.SpatialFareyInterval

/-! # Refining a rational measurement without knowing its denominator -/
@[expose] public section
noncomputable section
open Set
namespace ThreeBody.Space
namespace Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
variable {D n m k l : ℕ} {q p : ℚ} {G ε y d a b c : ℝ} {M : Masses}


lemma twice {a : ℝ} (ha : 0<a) : ∃ n : ℕ, ∀ k≥n, 2*(1/(2:ℝ)^k)<a := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0<a/2 by linarith only [ha]) (by norm_num : (1/2:ℝ)<1)
  refine ⟨n,fun k hk => ?_⟩
  have hl := (pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num) hk).trans_lt hn
  rw [div_pow,one_pow] at hl
  linarith only [hl]

theorem finish (q : ℚ) : ∃ n : ℕ, ∀ k≥n, ∀ p : ℚ, |p-q|≤1/2^k →
    decideInterval p (1/2^k)=some (quick q) := by
  obtain ⟨d,a,b,c,h⟩ := diagram
  have err {k : ℕ} {p : ℚ} (hx : |p-q|≤1/2^k) :
      |(p:ℝ)-q|≤1/(2:ℝ)^k := by
    simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_div,Rat.cast_one,
      Rat.cast_pow,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hx
  rcases lt_or_gt_of_ne (h.irrational q).1 with hl|hr
  · obtain ⟨n,hn⟩ := twice (sub_pos.mpr hl)
    refine ⟨n,fun k hk p hp => ?_⟩
    have he : d<((p-1/2^k:ℚ):ℝ) := by
      push_cast
      linarith only [hn k hk,(abs_le.mp (err hp)).1]
    rw [interval_eq h,ite_eq_left he,(test h q).mpr hl]
  obtain ⟨n,hn⟩ := twice (sub_pos.mpr hr)
  refine ⟨n,fun k hk p hp => ?_⟩
  have hv : ¬d<((p+1/2^k:ℚ):ℝ) := by
    push_cast
    linarith only [hn k hk,(abs_le.mp (err hp)).2]
  have hu : ¬d<((p-1/2^k:ℚ):ℝ) := by
    push_cast
    have h₀ : 0<(1/(2:ℝ)^k) := by positivity
    linarith only [hn k hk,(abs_le.mp (err hp)).2,h₀]
  have hi : quick q≠18 := mt (test h q).mp hr.not_gt
  have hm : quick q=16 := by
    unfold quick at hi ⊢
    split_ifs at hi ⊢ <;> omega
  rw [interval_eq h,ite_eq_right hu,ite_eq_right hv,hm]

theorem refine_until (hM : Input G q M) (X : ℕ → ℚ)
    (hX : ∀ k, |X k-q|≤1/2^k) :
    ∃ n : ℕ, ∀ k≥n, ∃ j, decideInterval (X k) (1/2^k)=some j ∧ price M j := by
  obtain ⟨n,hn⟩ := finish q
  exact ⟨n,fun k hk => ⟨_,hn k hk _ (hX k),hM.correct⟩⟩

end Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
end ThreeBody.Space
