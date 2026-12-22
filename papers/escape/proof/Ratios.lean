import LevelResult
import ParameterField
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Analysis.Real.Cardinality

/-! Countable exceptional set of joint levels for each fixed positive
mass triple. The parameter uses only dimensionless ratios. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial
variable (m : Data)

def massRatio (i : Bool) := if i then m.m₂/m.m₁ else m.m₃/m.m₁
def ratioMap : MvPolynomial Bool ℚ →+* ℝ := eval₂Hom (algebraMap ℚ ℝ) m.massRatio
def ratios : Subring ℝ := m.ratioMap.range

lemma ratio_two : m.m₂/m.m₁∈m.ratios := ⟨X true,eval₂Hom_X' _ _ _⟩
lemma ratio_three : m.m₃/m.m₁∈m.ratios := ⟨X false,eval₂Hom_X' _ _ _⟩

def gravityScale := m.G*m.m₁
def divisorScale := m.m₁^3*(m.gravityScale*m.gravityScale)
lemma scale_formula : m.divisorScale=m.G^2*m.m₁^5 := by
  unfold divisorScale gravityScale;ring
lemma gravity_positive : 0<m.gravityScale := mul_pos m.hG m.h₁
lemma scale_positive : 0<m.divisorScale :=
  mul_pos (pow_pos m.h₁ _) (mul_pos m.gravity_positive m.gravity_positive)
def parameter (h : ℝ) (ℓ : V ℝ) := h*(ℓ ⋆₃ ℓ)*m.divisorScale⁻¹
def exceptional (ℓ : V ℝ) := {h : ℝ | IsAlgebraic m.ratios (m.parameter h ℓ)}
def independent (h : ℝ) (ℓ : V ℝ) := Transcendental m.ratios (m.parameter h ℓ)

lemma parameter_inj {ℓ : V ℝ} (l : ℓ≠0) : Function.Injective (fun h => m.parameter h ℓ) :=
  fun _ _ e => mul_right_cancel₀ (norm_positive l).ne'
    (mul_right_cancel₀ (inv_ne_zero m.scale_positive.ne') e)

theorem exceptional_countable {ℓ : V ℝ} (l : ℓ≠0) : (m.exceptional ℓ).Countable := by
  have : Countable (MvPolynomial Bool ℚ) := by
    rw [←Cardinal.mk_le_aleph0_iff, MvPolynomial.cardinalMk_eq_max]
    simp
  have : Countable m.ratios := Set.countable_range m.ratioMap
  exact (Algebraic.countable m.ratios ℝ).preimage (m.parameter_inj l)

theorem many {ℓ : V ℝ} (l : ℓ≠0) {a b : ℝ} (lt : a<b) :
    ∃ h∈Set.Ioo a b, m.independent h ℓ := by
  by_contra no
  have e : Set.Ioo a b⊆m.exceptional ℓ := fun h v =>
    Classical.byContradiction fun x => no ⟨h,v,x⟩
  exact lt.not_ge (Cardinal.Real.Ioo_countable_iff.mp ((m.exceptional_countable l).mono e))

lemma nonzero_independent {h ℓ} (g : m.independent h ℓ) : h≠0 ∧ ℓ≠0 := by
  have n := Transcendental.ne_zero g
  constructor <;> rintro rfl <;> simp [parameter] at n

#print axioms exceptional_countable
#print axioms many
end
end Three.RealPhase.Data
