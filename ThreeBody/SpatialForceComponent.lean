module

public import ThreeBody.SpatialForceRadicals

/-! # An exact equality for one body in all three spatial coordinates -/
@[expose] public section
open Set Real
namespace ThreeBody.Exact.Parameters
open ThreeBody.Space ThreeBody.Space.Horizon.RadialTime

variable {p : Parameters} {Q V : Triple 3} {A B C J : Vec 3}

lemma component_iff (p : Parameters) (Q : Triple 3) (A B C J : Vec 3) (i : Fin 3) :
    p.component Q A B C J i = .eq ↔
    (p.real.spread (embed Q) • (p.real.G • weighted (embed Q) (point A) (point B) (point C)) +
      p.real.binding (embed Q) • point J) i = 0 := by
  have hx : 0 ≤ x Q := norm_nonneg_rat _
  have hy : 0 ≤ y Q := norm_nonneg_rat _
  have hz : 0 ≤ z Q := norm_nonneg_rat _
  rw [component,(ordering_iff _ _ _ _ _ hx hy hz (le_refl 0)).2.1]
  simp only [Rat.cast_zero,zero_mul,zero_add,add_zero]
  push_cast
  rw [p.size_cast,x_cast,y_cast,z_cast,Uniform.d12,Uniform.d23,Uniform.d13,
    one_term _ _ _ _ (norm_nonneg _),one_term _ _ _ _ (norm_nonneg _),
    one_term _ _ _ _ (norm_nonneg _)]
  rw [← mul_eq_zero_iff_left p.real.grav.ne']
  have h₁ : (p.a:ℝ) = p.real.m₁ := rfl
  have h₂ : (p.b:ℝ) = p.real.m₂ := rfl
  have h₃ : (p.c:ℝ) = p.real.m₃ := rfl
  have hw (X : Vec 3) : (X i:ℝ) = point X i := rfl
  simp only [h₁,h₂,h₃,hw,weighted,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
    Masses.binding]
  ring_nf

theorem balanced_iff (p : Parameters) (Q : Triple 3) (A B C J : Vec 3) :
    p.balanced Q A B C J = true ↔
      p.real.spread (embed Q) •
        (p.real.G • weighted (embed Q) (point A) (point B) (point C)) +
        p.real.binding (embed Q) • point J = 0 := by
  rw [balanced,decide_eq_true_eq]
  simp only [component_iff]
  exact ⟨fun h => by ext i; exact h i, fun h i => by rw [h]; rfl⟩

end ThreeBody.Exact.Parameters
