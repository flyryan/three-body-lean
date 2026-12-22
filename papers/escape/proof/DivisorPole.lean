import DivisorOccurs

/-! The residue of the radial discriminant at a binary divisor is a unit. -/
namespace Three.Divisor
noncomputable section
open ZPlane ZPlane.Body Charted MvPolynomial
variable {k K : Type*} [Field k] [Field K] {ι : k →+* K} {v : Fin 4 → K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {R T : Subring K} {x y z u : K}
    {i j : Fin 3} {D : K → K}


lemma old_inv (l : x∈ι.range) : x⁻¹∈ι.range := by
  obtain ⟨r,rfl⟩ := l
  exact ⟨r⁻¹,map_inv₀ _ _⟩

def residue (P : Body K) : K := 8*P.inertia*P.κ 0

def rest (P : Body K) (w : K) : K :=
  w^2+8*P.inertia*(P.h+P.κ 1/P.ρ 1+P.κ 2/P.ρ 2)

lemma discriminant (P : Body K) {w : K} (k : P.ρ 0≠0) :
    P.ρ 0*(w^2+4*P.inertia*P.speed)=residue P+P.ρ 0*rest P w := by
  unfold speed potential tri residue rest
  simp only [div_eq_mul_inv]
  linear_combination 8*P.inertia*P.κ 0*(mul_inv_cancel₀ k)

variable [CharZero K] (M : P.Model ι.range) (h : Prime p)
    (n : (P.q 0)⁻¹∉ringAt ι P.cols h)
include M h n

lemma unit_residue :
    residue P∈ringAt ι P.cols h ∧ (residue P)⁻¹∈ringAt ι P.cols h ∧ residue P≠0 := by
  let R := ringAt ι P.cols h
  have k (x : K) (l : x∈ι.range) : x∈R := value ι _ h l
  have v₈ : (8:K)∈ι.range := ⟨8,map_ofNat ι 8⟩
  refine ⟨R.mul_mem (R.mul_mem (k 8 v₈) (inertial h)) (k _ (M.k 0)),?_,
    mul_ne_zero (mul_ne_zero (by norm_num) M.good.ni) (M.good.nk 0)⟩
  rw [residue,mul_inv,mul_inv]
  exact R.mul_mem (R.mul_mem (k _ (old_inv v₈)) (inertia_unit M h n)) (k _ (old_inv (M.k 0)))

end
end Three.Divisor
