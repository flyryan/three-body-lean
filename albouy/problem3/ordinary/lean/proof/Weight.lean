import Grading
/-! Velocity degree of the free and force terms. -/
namespace Three
noncomputable section
open MvPolynomial SquareClasses
variable {K : Type*} [Field K] {D : Poly K → Poly K}

def linearCoeff (d : Law D) : Subring K where
  carrier := {x | Hom 1 (D (C x))}
  zero_mem' := by
    change Hom 1 (D (C 0))
    rw [map_zero,d.zero]
    exact homzero _
  one_mem' := by
    change Hom 1 (D (C 1))
    rw [map_one,d.one]
    exact homzero _
  add_mem' := by
    intro a b ha hb
    change Hom 1 (D (C (a+b)))
    rw [map_add,d.add]
    exact IsHomogeneous.add ha hb
  neg_mem' := by
    intro a ha
    change Hom 1 (D (C (-a)))
    rw [map_neg,d.neg]
    exact IsHomogeneous.neg ha
  mul_mem' := by
    intro a b ha hb
    change Hom 1 (D (C (a*b)))
    rw [map_mul,prodD d,mul_comm (D (C a)) (C b)]
    exact (IsHomogeneous.C_mul ha b).add (IsHomogeneous.C_mul hb a)

lemma linearCoeff_field (d : Law D) : FieldInside (linearCoeff d) := by
  intro x h n
  refine ⟨x⁻¹,?_,mul_inv_cancel₀ n⟩
  have e := prodD d (C x) (C x⁻¹)
  rw [←map_mul,mul_inv_cancel₀ n,map_one,d.one] at e
  have k : (C x: Poly K)*C x⁻¹=1 := by rw [←map_mul,mul_inv_cancel₀ n,map_one]
  have res : D (C x⁻¹) = -(C x⁻¹*(C x⁻¹*D (C x))) := by
    linear_combination -(C x⁻¹)*e-D (C x⁻¹)*k
  change Hom 1 (D (C x⁻¹))
  rw [res]
  exact ((IsHomogeneous.C_mul h x⁻¹).C_mul _).neg

lemma linearCoeff_root [CharZero K] (d : Law D) {r : K} (h : r*r∈linearCoeff d)
    (nr : r*r≠0) : r∈linearCoeff d := by
  change Hom 1 (D (C (r*r))) at h
  have nz := mul_ne_zero (show (2:K)≠0 by norm_num) (left_ne_zero_of_mul nr)
  have eq : D (C (r*r))=C (2*r)*D (C r) := by rw [map_mul,prodD d,map_mul,map_ofNat];ring
  have z := h.C_mul (2*r)⁻¹
  rw [eq,←mul_assoc,←map_mul,inv_mul_cancel₀ nz,map_one,one_mul] at z
  exact z

variable {P : Cover K}

lemma free_coeff [CharZero K] (d : Free D P.x P.y)
    (dc : ∀ a∈P.base, D (C a)=0) : ∀ x : K, Hom 1 (D (C x)) := by
  have c : P.base ≤ linearCoeff d.rule := by
    intro x hx
    change Hom 1 (D (C x))
    rw [dc _ hx]
    exact homzero _
  have x (i) : P.x i ∈ linearCoeff d.rule := by
    change Hom 1 (D (C (P.x i)))
    rw [d.posX]
    exact isHomogeneous_X _ _
  have y (i) : P.y i ∈ linearCoeff d.rule := by
    change Hom 1 (D (C (P.y i)))
    rw [d.posY]
    exact isHomogeneous_X _ _
  have z (i) : (P.x+P.y) i ∈ linearCoeff d.rule := (linearCoeff d.rule).add_mem (x i) (y i)
  exact P.generated (linearCoeff d.rule) c x y
    (linearCoeff_root d.rule (P.ax.symm ▸ dot_mem x) (P.ax.trans_ne P.nx))
    (linearCoeff_root d.rule (P.byy.symm ▸ dot_mem y) (P.byy.trans_ne P.ny))
    (linearCoeff_root d.rule (P.cz.symm ▸ dot_mem z) (P.cz.trans_ne P.nz))
    (linearCoeff_field d.rule)

lemma prod_vel (d : Law D) (dv : ∀ i, D (X i)=0) (m : Idx →₀ ℕ) :
    D (m.prod fun i n => X i ^ n)=0 := by
  have pow (i : Idx) (n : ℕ) : D (X i ^ n)=0 := by
    cases n with
    | zero => rw [pow_zero,d.one]
    | succ n => rw [powerD d,dv,mul_zero]
  unfold Finsupp.prod
  induction m.support using Finset.induction_on with
  | empty => rw [Finset.prod_empty,d.one]
  | @insert i s ne ih =>
    rw [Finset.prod_insert ne,prodD d,pow,ih,zero_mul,mul_zero,add_zero]

lemma free_hom (d : Law D) (dv : ∀ i, D (X i)=0)
    (hc : ∀ x : K, Hom 1 (D (C x))) (n : ℕ) (p : Poly K) (hp : Hom n p) :
    Hom (n+1) (D p) := by
  refine hom_induct (M:=fun n p => Hom (n+1) (D p)) ?_ ?_ ?_ hp
  · intro i; rw [d.zero];exact homzero _
  · intro i p q h l; rw [d.add];exact h.add l
  intro m a
  have h : Hom m.degree (m.prod fun i n => (X i : Poly K)^n) := by
    have t : Hom m.degree (monomial m (1:K)) := isHomogeneous_monomial _ rfl
    rwa [monomial_eq,map_one,one_mul] at t
  rw [monomial_eq,prodD d,prod_vel d dv,mul_zero,add_zero,mul_comm]
  exact h.mul (hc a)

lemma free_hc (d : Law D) (dv : ∀ i, D (X i)=0)
    (hc : ∀ x : K, Hom 1 (D (C x))) (p : Poly K) (n : ℕ) :
    HC (n+1) (D p)=D (HC n p) :=
  hom_inc d.add d.zero (free_hom d dv hc) p n

lemma free_deg (d : Law D) (dv : ∀ i, D (X i)=0)
    (hc : ∀ x : K, Hom 1 (D (C x))) (p : Poly K) :
    (D p).totalDegree ≤ p.totalDegree+1 := by
  apply degree_via_components
  rintro (_|n) h
  · omega
  rw [free_hc d dv hc,hc_zero p (by omega),d.zero]

def force (A : Idx → K) (p : Poly K) := derivVec (C ∘ A) p
lemma force_law (A : Idx → K) : Law (force A) := deriv_law _
lemma force_C (A : Idx → K) (x : K) : force A (C x)=0 := derivVec_C _ _
lemma force_X (A : Idx → K) (i : Idx) : force A (X i)=C (A i) := derivVec_X _ _
lemma force_degree (A : Idx → K) (p : Poly K) :
    (force A p).totalDegree ≤ p.totalDegree-1 := by
  simpa [force] using (degree_derivVec (v:=C ∘ A) (fun i => (totalDegree_C _).le) p)

lemma hom_pderiv {p : Poly K} {n : ℕ} (h : Hom (n+1) p) (i : Idx) :
    Hom n (pderiv i p) := by
  intro m hm
  rw [coeff_pderiv] at hm
  have e := h (left_ne_zero_of_mul hm)
  have w : (Finsupp.weight (1:Idx → ℕ)) (Finsupp.single i 1)=1 := by
    rw [Finsupp.weight_single]
    rfl
  rw [map_add,w] at e
  exact Nat.add_right_cancel e

lemma force_hom (A : Idx → K) (n : ℕ) (p : Poly K) (h : Hom (n+1) p) :
    Hom n (force A p) :=
  IsHomogeneous.sum _ _ _ (fun i _ => (hom_pderiv h i).C_mul (A i))

lemma force_hc (A : Idx → K) (p : Poly K) (n : ℕ) :
    HC n (force A p)=force A (HC (n+1) p) := by
  apply hom_dec (force_law A).add (force_law A).zero _ (force_hom A)
  intro q h
  rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h.totalDegree_le),force_C]

#print axioms free_coeff
#print axioms force_hc
end
end Three
