import Vertical

/-! No invariant prime divisor is supported above a position equation. -/
namespace Three
noncomputable section
open MvPolynomial
variable {K R : Type*} [Field K] [Field R] {P : Cover K} {D : Poly K → Poly K}
    {B : Subring K} {I : Ideal (Poly B)} {A : Idx → K}

lemma cartesian_one (H : Chart R K P) (h : Positions P B) (div : Divisor I)
    {a : R} {r : B} (nr : r≠0) (e : H.e a=(r:K)) (v : C r∈I) : False := by
  have nz : (r:K)≠0 := fun z => nr (Subtype.ext z)
  have ma : H.e a⁻¹ ∈ B := h.const (by rw [←H.base];exact ⟨_,rfl⟩)
  let b : B := ⟨H.e a⁻¹,ma⟩
  have one : b*r=1 := by
    apply Subtype.ext
    change H.e a⁻¹*(r:K)=1
    rw [map_inv₀,e,inv_mul_cancel₀ nz]
  have m := I.mul_mem_left (C b) v
  rw [←map_mul,one,map_one] at m
  apply div.prime.ne_top
  apply top_unique
  intro x _
  simpa using I.mul_mem_left x m

theorem horizontal [CharZero K] (H : Chart R K P) (h : Positions P B)
    (d : Free D P.x P.y) (dc : ∀ t ∈ P.base, D (C t)=0)
    (div : Divisor I) (tan : Tangent I (motion D A))
    {b : B} (nb : b≠0) : C b∉I := by
  classical
  let : CharZero R := H.e.charZero
  intro m
  have nz : (b:K)≠0 := fun e => nb (Subtype.ext e)
  obtain ⟨p,np,hp⟩ := H.clears h d dc (b:K)⁻¹
  let a : B := ⟨H.atQ p*(b:K)⁻¹,hp⟩
  have ea : H.atQ p=((a*b:B):K) := (inv_mul_cancel_right₀ nz (H.atQ p)).symm
  let S (n : ℕ) :=
    ∃ (p : Poly R) (r : B), r≠0 ∧ C r∈I ∧ H.atQ p=(r:K) ∧ p.totalDegree=n
  have some : ∃ n, S n := by
    refine ⟨_,p,a*b,?_,?_,ea,rfl⟩
    · intro e; apply np;rw [ea,e];rfl
    · rw [map_mul];exact I.mul_mem_left _ m
  obtain ⟨q,r,nr,mr,eq,dq⟩ := Nat.find_spec some
  have no (i : Idx) : pderiv i q=0 := by
    by_contra ne
    obtain ⟨u,mu,eu⟩ := vertical_partial H d dc div tan nr mr eq i
    have nu : u≠0 := by
      intro z
      apply ne
      apply H.atQ_injective d dc
      rw [eu,z,map_zero]
      rfl
    have le := Nat.find_min' some (show S (pderiv i q).totalDegree from
      ⟨pderiv i q,u,nu,mu,eu,rfl⟩)
    have deg := deg_pderiv i q
    have z : q.totalDegree=0 := by omega
    rw [totalDegree_eq_zero_iff_eq_C.mp z,pderiv_C] at ne
    exact ne rfl
  have cq := no_partial no
  have c : H.e (q.coeff 0)=(r:K) := by
    conv_rhs => rw [←eq,cq]
    exact (eval₂Hom_C _ _ _).symm
  exact cartesian_one H h div nr c mr

#print axioms horizontal
end
end Three
