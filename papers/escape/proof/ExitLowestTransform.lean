import ExitLowestLimit

/-! An exact change of origin and scale. -/
namespace Three.ExitLowest
noncomputable section
open Polynomial ExitPartial ExitRank Filter Topology ExitInitial
variable {a b c L Y : Edge → ℝ} {s e t r x : ℝ} {f : MvPolynomial Edge ℝ} {F B : Polynomial Form} {d n : ℕ} {α β : ℝ}


def effect (a b c : Edge→ℝ) (s : ℝ) (L : Edge→ℝ) (α β t : ℝ) (i : Edge) :=
  α*((2*s+t*α)*a i+b i) + (2*β+t*β^2)*orbit a b c (s+t*α) i + (1+t*β)*L i

lemma at_zero (a b c : Edge→ℝ) (s : ℝ) (L : Edge→ℝ) (α β : ℝ) :
    effect a b c s L α β 0 =
      ExitShift.shift (RingHom.id ℝ) L (velocity a b s) (orbit a b c s) α (2*β) := by
  funext i
  simp only [effect,ExitShift.shift,velocity,tangent,zero_mul,add_zero,one_mul,RingHom.id_apply]
  ring

lemma reparam (u : t≠0) (v : 1+t*β≠0) :
    query a b c s (effect a b c s L α β t) t =
      query a b c (s+t*α) L (t/(1+t*β)) := by
  funext i
  simp only [query,effect,orbit,curve,RingHom.id_apply]
  field_simp
  ring

lemma powers (h : Initial a b c f B d n) (u : t≠0) (v : 1+t*β≠0) :
    (1+t*β)^d * test s (effect a b c s L α β t) t B =
      (1+t*β)^n * test (s+t*α) L (t/(1+t*β)) B := by
  have q:=h.law (s+t*α) L _ (div_ne_zero u v)
  rw [←reparam u v,div_pow,div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div] at q
  have f:=(div_eq_div_iff (pow_ne_zero _ v) (pow_ne_zero _ v)).mp q
  rw [←h.law _ _ _ u] at f
  apply mul_left_cancel₀ (pow_ne_zero d u)
  convert f.symm using 1 <;> ring

end
end Three.ExitLowest
