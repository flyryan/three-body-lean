import PlaneGauss
import Ambient

namespace Three.ZPlane
noncomputable section
open SquareClasses
variable {k K : Type*} [Field k] [Field K]

lemma field_image (φ : k →+* K) : FieldInside φ.range := by
  rintro _ ⟨x,rfl⟩ n
  exact ⟨_,⟨x⁻¹,rfl⟩,by rw [map_inv₀,mul_inv_cancel₀ n]⟩

lemma generated.fixed [CharZero K] {B : Subring K} {ρ : Fin 3 → K}
    (g : generated B ρ) (f : FieldInside B) (s : Indep B ρ) {x : K}
    (k : ∀ σ : K →+* K, (∀ y∈B, σ y=y) → σ x=x) : x∈B := by
  choose σ fix neg using g.sign f s
  have z := g.span f s x
  unfold tower at z
  have t2 := drop_root z (fix_root (fix_root (fix 2)
    (show σ 2 (ρ 0)=ρ 0 by rw [neg]; norm_num))
    (show σ 2 (ρ 1)=ρ 1 by rw [neg]; norm_num))
    (by rw [neg];simp) (k _ (fix 2))
  have t1 := drop_root t2 (fix_root (fix 1)
    (show σ 1 (ρ 0)=ρ 0 by rw [neg];norm_num))
    (by rw [neg];simp) (k _ (fix 1))
  exact drop_root t1 (fix 0) (by rw [neg];simp) (k _ (fix 0))

namespace Body
open MvPolynomial
variable {P : Body K} {ι : k →+* K} {S : Subring K} [CharZero K]
  (M : P.Model ι.range)

def Model.cart := (fraction M.table_injective).range

lemma Model.inside : P.Inside ι.range M.cart := by
  have sub : (P.table ι).range ≤ M.cart := by
    rintro _ ⟨f,rfl⟩
    exact ⟨_,fraction.of M.table_injective f⟩
  refine ⟨?_,?_,?_,?_,?_,field_image _⟩
  · rintro _ ⟨x,rfl⟩
    exact sub ⟨C x,eval₂Hom_C _ _ _⟩
  · exact sub ⟨X 0,eval₂Hom_X' _ _ 0⟩
  · exact sub ⟨X 1,eval₂Hom_X' _ _ 1⟩
  · exact sub ⟨X 2,eval₂Hom_X' _ _ 2⟩
  · exact sub ⟨X 3,eval₂Hom_X' _ _ 3⟩

lemma Model.least (h : P.Inside ι.range S) : M.cart ≤ S := by
  have a (p) : P.table ι p∈S := by
    unfold table
    induction p using MvPolynomial.induction_on with
    | C r => rw [eval₂Hom_C];exact h.sub ⟨r,rfl⟩
    | add f g u v => rw [map_add];exact S.add_mem u v
    | mul_X f i u =>
      rw [map_mul,eval₂Hom_X']
      apply S.mul_mem u
      fin_cases i
      · exact h.x
      · exact h.r
      · exact h.y
      · exact h.d
  rintro _ ⟨x,rfl⟩
  obtain ⟨p,q,hq,e⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 4) k) x
  have n := (map_ne_zero_iff _ M.table_injective).mpr (nonZeroDivisors.ne_zero hq)
  obtain ⟨w,hw,b⟩ := h.field _ (a q) n
  rw [←e,map_div₀,fraction.of,fraction.of,div_eq_mul_inv,inv_eq_of_mul_eq_one_right b]
  exact S.mul_mem (a p) hw

lemma Model.mem_q (i : Fin 3) : P.q i∈M.cart := by
  have h := M.inside
  have u := h.sub (M.a i)
  have v := h.sub (M.b i)
  rw [M.sq]
  exact M.cart.mul_mem (M.cart.add_mem (M.cart.mul_mem u h.x) (M.cart.mul_mem v h.r))
    (M.cart.add_mem (M.cart.mul_mem u h.y) (M.cart.mul_mem v h.d))

lemma Model.indep : Indep M.cart P.ρ := by
  obtain ⟨D,h,r⟩ := M.shift 0 0 (P.a 0) (P.b 0)
  have a := h.linear r h.law.zero h.law.zero (h.da 0) (h.db 0)
  exact restrict_seven (RingHom.id K) (fun _ u => M.least a u)
    (M.mem_q 0) (M.mem_q 1) (M.mem_q 2) (h.cuts M.good).seven

lemma Model.fixed {x : K} (h : ∀ σ : K →+* K, P.Fixed ι.range σ → σ x=x) :
    x∈M.cart := by
  have v := M.inside
  apply (M.generated v).fixed v.field M.indep
  intro σ s
  exact h σ ⟨fun _ t => s _ (v.sub t),s _ v.x,s _ v.r,s _ v.y,s _ v.d⟩

end Body
end
end Three.ZPlane
