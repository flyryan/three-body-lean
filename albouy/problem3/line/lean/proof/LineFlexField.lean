import LineRealFinal

/-! A compatible complex embedding and the entire constant field of the extended time derivative -/
namespace Three.LineFlex
noncomputable section
open ZPlane LineReal LineConstants LineNormals ComplexConjugate
variable {E L : Type*} [Field E] [Field L] {c : ℝ →+* E} {e : E →+* L} {j : ℂ →+* L} {a w : ℂ} {h r s t : ℝ} {x y u v : E} {F : E → E} {D W : L → L}


def Flex (F : E → E) (x y u v : E) := ∃ U, Law U ∧
    (∀ z, F z = 0 → U z = 0) ∧ U x = 0 ∧ U y = 0 ∧ (U u ≠ 0 ∨ U v ≠ 0)

def constants (d : Law D) : Subfield L where
  toSubring := d.ker
  inv_mem' := by
    intro z h
    by_cases n : z = 0
    · rw [n,_root_.inv_zero]
      exact d.zero
    obtain ⟨a,ha,b⟩ := d.field _ h n
    rwa [show z⁻¹=a from inv_eq_of_mul_eq_one_right b]

def inner (m : Lift e j F D) : ℂ →+* constants m.law :=
  j.codRestrict _ m.fixed

lemma lift_complex (c : ℝ →+* E) (e : E →+* L) [IsAlgClosed L] :
    ∃ j : ℂ →+* L, Place c e j := by
  let : Algebra ℝ L := (e.comp c).toAlgebra
  let ι := IsAlgClosed.lift (R := ℝ) (S := ℂ) (M := L)
  exact ⟨ι.toRingHom,⟨fun r => ι.commutes r⟩⟩

end
end Three.LineFlex
