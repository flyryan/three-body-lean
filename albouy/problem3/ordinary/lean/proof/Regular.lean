import Newton
/-! The leading term and the term two degrees lower of a conserved
polynomial give all three regularity tests. Degrees 0 and 1 are
handled without any subtraction convention for negative indices. -/
namespace Three.System
noncomputable section
open MvPolynomial
variable {R K : Type*} [Field R] [Field K] [CharZero K] (M : System R K)
    {G p : Poly K}

lemma pulse_of_odd (e : Edge) (h : M.D p=2*M.F e G) :
    Pulse M.D (M.q e ⋆₃ M.q e) (M.q e ⋆₃ M.vel e) (M.W e G)
      (C (2*M.κ e)⁻¹*(C (M.rho e)*p)) := by
  have c : (2*M.κ e)⁻¹∈M.P.base :=
    base_inverse M.H (M.P.base.mul_mem
      (by rw [←M.H.base];exact ⟨2,map_ofNat _ _⟩) (M.coupling e))
  have k : (2*M.κ e)⁻¹*(M.rho e)^3*2*M.strength e=1 := by
    have a := M.active e
    have b := M.rho_nz e
    unfold strength
    field_simp
  have v := congrArg (C : K →+* Poly K) k
  rw [map_mul,map_mul,map_mul,map_pow,map_one,map_ofNat] at v
  unfold Pulse
  rw [←M.length,←M.rho_rate,prodD M.law,prodD M.law,M.dc _ c,h,F]
  linear_combination M.W e G*v

theorem regular (fg : M.D G=0) (hg : G∈M.H.L)
    (next : M.D p+force M.acceleration G=0) (e : Edge) : M.Regular e G := by
  rw [M.force_eq,←sub_eq_add_neg,sub_eq_zero] at next
  obtain ⟨t,eq⟩ := M.odd_first hg next e
  exact M.first_test fg hg e (M.pulse_of_odd e eq)

lemma degree_zero (p : Poly K) : HC 0 (M.D p)=0 := by
  induction p using MvPolynomial.induction_on' with
  | add a b ha hb =>
    unfold HC at *
    rw [M.law.add,map_add,ha,hb,zero_add]
  | monomial m a =>
    have h : Hom m.degree (monomial m a) := isHomogeneous_monomial _ rfl
    have k := free_hom M.law M.dX (free_coeff M.free M.dc) _ _ h
    rw [hc_hom k]
    simp

lemma free_top (h : M.flow p=0) : M.D (HC p.totalDegree p)=0 := by
  have c := congrArg (HC (p.totalDegree+1)) h
  have u := free_hc M.law M.dX (free_coeff M.free M.dc) p p.totalDegree
  have v : HC (p.totalDegree+1) (force M.acceleration p)=0 :=
    hc_zero _ ((force_degree _ _).trans_lt (by omega))
  unfold HC at *
  rw [flow,motion,map_add,u,v,map_zero,add_zero] at c
  exact c

lemma equation (h : M.flow p=0) :
    ∃ k, M.D k+force M.acceleration (HC p.totalDegree p)=0 := by
  have c (i) := congrArg (HC i) h
  have d (i) := force_hc M.acceleration p i
  have u (i) := free_hc M.law M.dX (free_coeff M.free M.dc) p i
  cases p.totalDegree with
  | zero =>
    refine ⟨0,?_⟩
    unfold HC
    rw [M.law.zero,homogeneousComponent_zero,force_C,zero_add]
  | succ m =>
    have e := c m
    have z := d m
    unfold HC at e z
    rw [flow,motion,map_add,z,map_zero] at e
    cases m with
    | zero =>
      refine ⟨0,?_⟩
      have t := M.degree_zero p
      unfold HC at t
      rw [t] at e
      rw [M.law.zero]
      exact e
    | succ n =>
      have t := u n
      unfold HC at t
      rw [t] at e
      exact ⟨_,e⟩

theorem leading (h : M.flow p=0) (np : p≠0) :
    ∃ a : K, a≠0 ∧ M.D (C a)=0 ∧
    ∃ G∈M.H.L, G=C a*HC p.totalDegree p ∧ M.D G=0 ∧ ∀ e, M.Regular e G := by
  let : CharZero R := M.H.e.charZero
  let : Infinite R := Infinite.of_injective (Nat.cast : ℕ → R) Nat.cast_injective
  obtain ⟨a,r,na,er,_,fr⟩ := full_free_motion M.H M.free M.dc (top_nz np)
    (by rw [M.free_top h];exact dvd_zero _)
  have da : M.D (C a)=0 := by
    rw [prodD M.law,M.free_top h,mul_zero,add_zero] at fr
    exact (mul_eq_zero.mp fr).resolve_right (top_nz np)
  have raw : C a*HC p.totalDegree p∈M.H.L := ⟨_,er⟩
  refine ⟨a,na,da,_,raw,rfl,fr,?_⟩
  obtain ⟨b,eb⟩ := M.equation h
  apply M.regular (p:=C a*b) fr raw
  rw [prodD M.law,prodD (force_law _),da,force_C,zero_mul,zero_add,zero_mul,zero_add,←mul_add,eb,mul_zero]

#print axioms leading
end
end Three.System
