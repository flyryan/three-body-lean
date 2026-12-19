import ConeChart

/-! A prime position polynomial remains prime in the position
polynomial ring over the velocity cone. The residue field need not
admit an ordering. -/
namespace Three
noncomputable section
open MvPolynomial
namespace ConeChart
variable {E : Type} [Field E] {T : Poly ℝ} {F : Poly E} (k : Poly ℝ →+* E)
  (h : MvPolynomial.map (k.comp C) T=F)

lemma residue {d : Poly ℝ} (a : ∀ p, k p=0 ↔ d∣p) (s : Solvable T)
    (p : Ring T) : realize k h p=0 ↔ position T d∣p := by
  constructor
  · intro z
    obtain ⟨q,b,rfl⟩ := change_normal T s p
    have r := (C_dvd_iff_map_hom_eq_zero k d a q).mpr (realize_zero k h s b z)
    rw [←change_C]
    exact map_dvd (interchange T) r
  · rintro ⟨q,rfl⟩
    rw [map_mul,realize_position,(a d).mpr (dvd_refl _),map_zero,map_zero,zero_mul]

include h in
lemma prime_pos (n : Prime T) (s : Solvable T) (t : Prime F)
    {d : Poly ℝ} (u : Prime d) (a : ∀ p, k p=0 ↔ d∣p) : Prime (position T d) := by
  have _i : (Ideal.span {T}).IsPrime := (Ideal.span_singleton_prime n.ne_zero).mpr n
  have _j : (Ideal.span {F}).IsPrime := (Ideal.span_singleton_prime t.ne_zero).mpr t
  have i := MvPolynomial.map_injective (σ:=Idx) (scalar T) (scalar T).injective
  refine ⟨(map_ne_zero_iff _ i).mpr u.ne_zero,?_,?_⟩
  · intro e
    exact one_ne_zero ((map_one (realize k h)).symm.trans ((residue k h a s 1).mpr e.dvd))
  · intro p q b
    have z := (residue k h a s _).mpr b
    rw [map_mul] at z
    exact (mul_eq_zero.mp z).imp (residue k h a s _).mp (residue k h a s _).mp

def Avoids (x : Ring T) := ∀ d : Poly ℝ, Prime d → ¬position T d∣x

lemma cancel_pos [IsDomain (hypersurface T)] (u : ∀ d : Poly ℝ, Prime d → Prime (position T d))
    {x : Ring T} (n : Avoids x) {d : Poly ℝ} (nd : d≠0)
    {y : Ring T} (v : position T d∣x*y) : position T d∣y := by
  induction d using UniqueFactorizationMonoid.induction_on_prime generalizing y with
  | h₁ => exact (nd rfl).elim
  | h₂ a e => exact (e.map (position T)).dvd
  | h₃ a p nz g ih =>
    rw [map_mul] at v ⊢
    have b := u p g
    obtain ⟨z,rfl⟩ := (b.dvd_or_dvd (dvd_trans (dvd_mul_right _ _) v)).resolve_left (n p g)
    rw [mul_left_comm x] at v
    exact mul_dvd_mul_left _ (ih nz ((mul_dvd_mul_iff_left b.ne_zero).mp v))

lemma avoids_of_least [IsDomain (hypersurface T)] {p : Ring T} (z : p≠0)
    (small : ∀ d : Poly ℝ, d≠0 → ∀ q, p=position T d*q → p.totalDegree≤q.totalDegree) :
    Avoids p := by
  intro d hd h
  obtain ⟨q,e⟩ := h
  have u := small d hd.ne_zero q e
  have i := (scalar T).injective
  have t : (position T d).totalDegree=d.totalDegree := by
    unfold position
    unfold MvPolynomial.totalDegree
    rw [MvPolynomial.support_map_of_injective _ i]
  have v : 0<d.totalDegree := poly_high hd.ne_zero hd.not_isUnit
  rw [e] at z u
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul z) (right_ne_zero_of_mul z),t] at u
  omega
end ConeChart

namespace RealPhase.Data
open ConeChart
variable (m : Data)

lemma basic_real : Prime m.basicT := by
  have h := m.basic_prime (RingHom.id ℝ)
  have e : MvPolynomial.map (RingHom.id ℝ)=RingHom.id (Poly ℝ) := by
    apply MvPolynomial.ringHom_ext
    · intro c;rw [map_C];rfl
    · intro i;rw [map_X];rfl
  rw [e] at h
  exact h

lemma basic_span : (Ideal.span {m.basicT}).IsPrime :=
  (Ideal.span_singleton_prime m.basic_real.ne_zero).mpr m.basic_real

theorem real_position_prime (d : Poly ℝ) (n : Prime d) : Prime (ConeChart.position m.basicT d) := by
  let I : Ideal (Poly ℝ) := Ideal.span {d}
  have _i : I.IsPrime := (Ideal.span_singleton_prime n.ne_zero).mpr n
  apply System.into_closed (A:=(Poly ℝ) ⧸ I)
  intro E _ _ φ inj
  let k := φ.comp (Ideal.Quotient.mk I)
  let _c : CharZero E := by
    constructor
    intro x y h
    exact Nat.cast_injective (R:=ℝ) ((k.comp C).injective (by rw [map_natCast,map_natCast,h]))
  apply prime_pos k rfl m.basic_real m.basic_solves (m.basic_prime (k.comp C)) n
  intro p
  rw [show k p=φ (Ideal.Quotient.mk I p) from rfl,map_eq_zero_iff φ inj,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton

#print axioms real_position_prime
end RealPhase.Data
end
end Three
