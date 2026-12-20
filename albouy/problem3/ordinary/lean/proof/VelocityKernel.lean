import VelocityPolynomial
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Ideal.UFD

namespace Three.ZPlane.UV
noncomputable section
variable {K E : Type*} [Field K] [Field E]

lemma height_two {I : Ideal (UV K)} [I.IsPrime] (h : ¬ I.IsPrincipal) :
    I.IsMaximal := by
  have d : ringKrullDim (UV K) = 2 := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field]
    simp
  let : FiniteRingKrullDim (UV K) := by
    rw [finiteRingKrullDim_iff_ne_bot_and_top,d]
    norm_num
    intro z
    exact (show (2:ℕ∞)≠⊤ by simp) (WithBot.coe_injective z)
  apply Ideal.isMaximal_of_height_eq_ringKrullDim
  apply le_antisymm (Ideal.height_le_ringKrullDim_of_isPrime (I:=I))
  have pos : I.height≠0 := by
    intro v
    rw [Ideal.height_eq_zero_iff_eq_bot] at v
    apply h;rw [v];infer_instance
  have a : 1≤I.height := Order.one_le_iff_ne_zero.mpr pos
  have b : 1<I.height := lt_of_le_of_ne a
    (fun e => h (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one e.symm))
  have c : 2≤I.height := by
    by_contra! v
    exact b.not_ge ((ENat.lt_add_one_iff (by simp : (1:ℕ∞)≠⊤)).mp v)
  rw [d]
  exact WithBot.coe_le_coe.mpr c

lemma principal_or_maximal (φ : UV K →+* E) :
    (∃ p, ∀ f, φ f=0 ↔ p∣f) ∨ (RingHom.ker φ).IsMaximal := by
  let := RingHom.ker_isPrime φ
  by_cases h : (RingHom.ker φ).IsPrincipal
  · obtain ⟨p,e⟩ := h.principal
    left;refine ⟨p,fun f => ?_⟩
    rw [←RingHom.mem_ker,e,Ideal.submodule_span_eq,Ideal.mem_span_singleton]
  · exact Or.inr (height_two h)

end
end Three.ZPlane.UV
