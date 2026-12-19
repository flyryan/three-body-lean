import RealLift

/-! The kinetic energy is Cartesian.  A single positive potential term
resolves the sign of its distance root. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial
variable (m : Data)

lemma T_plain : m.T∈cartIn.range := by
  let B := cartIn.range
  have s (r) : sc r∈B := ⟨_,cart_c _⟩
  have a (i) : edgeV .x i∈B := ⟨_,cart_v (.inl i)⟩
  have b (i) : edgeV .y i∈B := ⟨_,cart_v (.inr i)⟩
  have u (i) : m.P₁ i∈B := B.mul_mem (s _) (B.add_mem (B.mul_mem (s _) (a i))
    (B.mul_mem (s _) (b i)))
  have v (i) : m.P₂ i∈B := B.mul_mem (s _) (B.add_mem (B.mul_mem (s _) (a i))
    (B.mul_mem (s _) (b i)))
  have dot {x y : V Phase} (c : ∀ i, x i∈B) (d : ∀ i, y i∈B) : x ⋆₃ y∈B :=
    B.add_mem (B.add_mem (B.mul_mem (c 0) (d 0)) (B.mul_mem (c 1) (d 1))) (B.mul_mem (c 2) (d 2))
  exact B.mul_mem (s _) (B.add_mem (dot a u) (dot b v))

def grav (e : Edge) : Phase := C (m.term e)
lemma U_sum : m.U=m.grav .x+m.grav .y+m.grav .z := by
  have a (x y : domain) : (C (x+y):Phase)=C x+C y := (C : domain →+* Phase).map_add' x y
  rw [U,a,a];rfl

lemma grav_mul (e) : m.grav e*rootVar e=sc (m.coupling e) := by
  rw [grav,term,map_mul,mul_assoc]
  change sc (m.coupling e)*(invVar e*rootVar e)=sc (m.coupling e)
  rw [mul_comm (invVar _),inverses,mul_one]

lemma grav_pos {r} (a : m.Valid r) (e) : 0<observe (relative r) (m.grav e) := by
  have k := r.1.admissible.mpr a.1
  change 0<sample r.1.pair r.2.pair (C (m.term e))
  rw [sample_eq k,at_C,m.value_term]
  exact div_pos (m.coupling_pos e) (lt_of_le_of_ne (Real.sqrt_nonneg _) (k e).symm)

variable {F : Type} [CommRing F] [IsDomain F] {φ ψ : Phase →+* F}
  (same : ∀ p, ψ (cartIn p)=φ (cartIn p))
include same
lemma signed_root (e) : ψ (rootVar e)=φ (rootVar e) ∨ ψ (rootVar e)= -φ (rootVar e) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [←map_pow,←map_pow,←cart_square,same]

lemma signed_grav (e) : ψ (m.grav e)=φ (m.grav e) ∨ ψ (m.grav e)= -φ (m.grav e) := by
  have k : ψ (m.grav e)*ψ (rootVar e)=φ (m.grav e)*φ (rootVar e) := by
    rw [←map_mul,←map_mul,m.grav_mul,←cart_c,same]
  have u := (root_unit e).map ψ
  rcases signed_root same e with h|h
  · left
    apply u.mul_right_cancel
    rw [k,h]
  right
  apply u.mul_right_cancel
  rw [k,h,neg_mul_neg]
end
end Three.RealPhase.Data
