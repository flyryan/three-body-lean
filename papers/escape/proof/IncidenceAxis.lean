import IncidenceTranslation

/-! Every identity in a translation-stable ideal vanishing at the origin vanishes along the translation axis. -/
namespace Three.Incidence
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}


open Polynomial

lemma through_origin (u : Restriction.All I) (v : ∀ p∈I, MvPolynomial.eval (pack x₀ y₀) p=0) :
    ∀ p∈I, MvPolynomial.eval (pack 0 0) p=0 := by
  intro f j
  simpa only [zero_smul,add_zero] using u.closed v 0 0 0 0 f j

lemma through_axis (z : V ℝ) (w : Maintains (delta z) I)
    (v : ∀ p∈I, MvPolynomial.eval (pack 0 0) p=0) :
    ∀ p∈I, MvPolynomial.eval (pack 0 z) p=0 := by
  have c (n : ℕ) : ∀ f∈I, (path z f).coeff n=0 := by
    induction n with
    | zero =>
      intro f g
      rw [coeff_zero_eq_eval_zero,value,zero_smul,v f g]
    | succ n h =>
      intro f g
      have a := h _ (w f g)
      rw [←step,coeff_derivative] at a
      exact (mul_eq_zero.mp a).resolve_right (by positivity)
  intro f g
  have a : path z f=0 := by ext i; rw [coeff_zero];exact c i f g
  have b := value z 1 f
  rw [a,eval_zero,one_smul] at b
  exact b.symm

end
end Three.Incidence
