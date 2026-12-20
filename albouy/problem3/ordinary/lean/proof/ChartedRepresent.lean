import ChartedSubstitute

/-! Clearing all denominators present after substitution. -/
namespace Three.Charted
noncomputable section
open ZPlane ZPlane.Body ZPlane.UV LogPole
variable {K L : Type*} [Field K] [Field L] {ι : K →+* L}
  {a b d t x y : L} {u e v : K} {S : Subring L} {p f : UV K} {P : Body K}


lemma clearC (_a : t∈S) (h : LogPole.Clears S t x) :
    LogPole.Clears (charts S) (c t) (c x) := by
  obtain ⟨n,l⟩ := h
  exact ⟨n,by rw [←map_pow,←map_mul];exact chart_C l⟩

lemma all_clear (a : t∈S) (k : ∀ x, LogPole.Clears S t (ι x))
    (m : LogPole.Clears S t b⁻¹) (p : UV K) :
    LogPole.Clears (charts S) (c t) (subUV ι b p) := by
  let T := cleared (charts S) (chart_C a)
  have e : c b⁻¹∈T := clearC a m
  change subUV ι b p∈T
  induction p using MvPolynomial.induction_on with
  | C x => rw [sub_c];exact clearC a (k x)
  | add p q r s => rw [map_add];exact T.add_mem r s
  | mul_X p i h =>
    rw [map_mul]
    apply T.mul_mem h
    fin_cases i
    · change subUV ι b U∈T
      rw [sub_u]
      exact T.mul_mem e (immediate (chart_X _ _))
    · change subUV ι b UV.V∈T
      rw [sub_v]
      exact T.mul_mem e (immediate (chart_X _ _))

lemma scale_clear (a : t∈S) (k : ∀ x, LogPole.Clears S t (ι x))
    (m : LogPole.Clears S t b⁻¹) (l : d∈S) (p : UV K) :
    LogPole.Clears (charts S) (c t) (c d*subUV ι b p) :=
  (cleared (charts S) (chart_C a)).mul_mem
    (immediate (chart_C l)) (all_clear a k m p)

end
end Three.Charted
