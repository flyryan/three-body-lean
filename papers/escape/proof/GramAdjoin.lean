import FamilyFinal

/-! A coordinate that moves under a symmetry fixing all previous coordinates
is free even modulo a preserved prime. No regularity assumption on real
generators of the prime is needed. -/
namespace Three.Symmetry.Gram
noncomputable section
open Polynomial

variable {A : Type} [CommRing A] {S : Subring A} {P J : Ideal A}
  {D : A → A} {u : A}

def more (S : Subring A) (u : A) : Subring A :=
  (eval₂RingHom S.subtype u).range

lemma sub (u : A) : S ≤ more S u := by
  intro x h
  exact ⟨C ⟨x,h⟩,eval₂_C _ _⟩

lemma mem (u : A) : u∈more S u := ⟨X,eval₂_X _ _⟩

lemma diff (d : Law D) (b : ∀ a∈S, D a=0) (p : S[X]) :
    D (eval₂ S.subtype u p)=eval₂ S.subtype u (derivative p)*D u := by
  induction p using Polynomial.induction_on with
  | C a => rw [eval₂_C,show D (S.subtype a)=0 from b _ a.property,derivative_C,eval₂_zero,zero_mul]
  | add p q h k => rw [eval₂_add,d.add,h,k,map_add,eval₂_add,add_mul]
  | monomial n a h =>
    rw [pow_succ,←mul_assoc,derivative_mul,derivative_X,mul_one,eval₂_mul,d.mul,h,
      eval₂_add]
    simp only [eval₂_mul,eval₂_X,RingHom.id_apply];ring

lemma fixed (d : Law D) (b : ∀ a∈S, D a=0)
    (h : D u=0) : ∀ a∈more S u, D a=0 := by
  rintro _ ⟨p,rfl⟩
  exact (diff d b p).trans (by rw [h,mul_zero])

lemma free (c : ℝ →+* A) (q : P.IsPrime) (d : Law D) (t : Maintains D P)
    (b : ∀ a∈S, D a=0) (w : D u∉P)
    (g : S[X]) (e : eval₂ S.subtype u g ∈ P) (n : ℕ) : (g.coeff n).val ∈ P := by
  classical
  let := q
  let B := A ⧸ P
  let E := FractionRing B
  let i := algebraMap B E
  let φ := i.comp (Ideal.Quotient.mk P)
  let ψ := φ.comp S.subtype
  have ker (x) : φ x=0 ↔ x∈P := by
    rw [RingHom.comp_apply,map_eq_zero_iff i (IsFractionRing.injective B E)]
    exact Ideal.Quotient.eq_zero_iff_mem
  let : CharZero E := charZero_into (φ.comp c)
  apply (ker _).mp
  change ψ (g.coeff n)=0
  rw [←coeff_map]
  suffices g.map ψ = 0 by rw [this,coeff_zero]
  by_contra h
  induction z : (g.map ψ).natDegree using Nat.strong_induction_on generalizing g with
  | ind k ih =>
    have ev : eval (φ u) (g.map ψ) = 0 := by
      rw [eval_map,←hom_eval₂]
      exact (ker _).mpr e
    have hn : (g.map ψ).natDegree ≠ 0 := by
      intro a
      rw [eq_C_of_natDegree_eq_zero a,eval_C] at ev
      exact h (by rw [eq_C_of_natDegree_eq_zero a,ev,map_zero])
    have l := t _ e
    rw [diff d b] at l
    have m := (q.mem_or_mem l).resolve_right w
    have v : (derivative g).map ψ ≠ 0 := by
      rw [←derivative_map]
      exact fun a => hn (derivative_eq_zero.mp a)
    have lt := natDegree_derivative_lt hn
    rw [derivative_map] at lt
    exact ih _ (lt.trans_eq z) (derivative g) m v rfl

lemma adjoin (c : ℝ →+* A) (q : P.IsPrime) (d : Law D) (t : Maintains D P)
    (b : ∀ a∈S, D a=0) (w : D u∉P) (a : Agrees S P J) :
    Agrees (more S u) P J := by
  rintro _ ⟨g,rfl⟩ h
  let π := Ideal.Quotient.mk J
  have z : g.map (π.comp S.subtype) = 0 := by
    ext n
    rw [coeff_map,coeff_zero,RingHom.comp_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (a _ (g.coeff n).property (free c q d t b w g h n))
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π (eval₂ S.subtype u g)=0
  rw [hom_eval₂,←eval_map,z,eval_zero]

#print axioms adjoin
end
end Three.Symmetry.Gram
