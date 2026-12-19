import VelocityChart

/-! An invariant divisor can be given a cofactor of degree at most
one, after rescaling by a function of the positions alone. -/
namespace Three.ZPlane
noncomputable section
open Polynomial
namespace UV
variable {K E : Type*} [Field K] [Field E] {φ : K[X] →+* E} {t : E}

lemma sky_c (φ : K[X] →+* E) (t : E) (a : K) : sky φ t (c a)=C (φ (C a)) := at_c _ _ _ _

lemma sky_mem (φ : K[X] →+* E) (mt : t∈φ.range) (p : UV K) (i) :
    (sky φ t p).coeff i∈φ.range := by
  rw [sky_coeff];exact φ.range.mul_mem ⟨_,rfl⟩ (φ.range.pow_mem mt _)

lemma linear_even (w : Parameter φ) (nt : t≠0) {f : UV K}
    (h : (sky φ t f).natDegree≤1) : f+reverse f=c (initial (f+reverse f)) := by
  apply sky_constant w nt
  apply Nat.eq_zero_of_le_zero
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i k
  rw [map_add,coeff_add,reverse_coeff]
  by_cases e : i=1
  · simp [e]
  rw [coeff_eq_zero_of_natDegree_lt (by omega : (sky φ t f).natDegree < i),zero_mul,add_zero]

lemma multiply {D : UV K → UV K} (d : Law D) {p f : UV K} (e : D p=f*p)
    {a : K} (n : a≠0) : ∃ r, D (c a*p)=r*(c a*p) := by
  have inv : c a⁻¹*c a=1 := by rw [←map_mul,inv_mul_cancel₀ n,map_one]
  refine ⟨D (c a)*c a⁻¹+f,?_⟩
  rw [prodD d,e]
  linear_combination -D (c a)*p*inv

lemma drop {p : E[X]} (h : p.natDegree≤2) (b : p.coeff 2=0) : p.natDegree≤1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n u
  rcases le_or_gt n 2 with a|a
  · rw [show n=2 by omega,b]
  exact coeff_eq_zero_of_natDegree_lt (h.trans_lt a)

end UV
namespace Body.PlanarChart
open UV
variable {k K E : Type*} [Field k] [Field K] [Field E] [CharZero K]
  {ι : k →+* K} {P : Body K} {φ : K[X] →+* E} {q : Coordinates E}
  {D : UV K → UV K} (h : P.PlanarChart ι.range φ q) (d : P.Scaled ι.range D)
include h d

lemma highest {p f : UV K} (n : p≠0) (e : D p=f*p) :
    (sky φ q.t f).natDegree≤2 ∧ q.t^2*q.stream (sky φ q.t p).leadingCoeff=
      (sky φ q.t f).coeff 2*(sky φ q.t p).leadingCoeff := by
  have nz := (map_ne_zero_iff _ (sky_injective h.toParameter h.tests.nt)).mpr n
  exact (P.map (φ.comp C)).top_mult q nz (by rw [←h.scaled d,e,map_mul])

theorem rescale {p f : UV K} (n : p≠0) (e : D p=f*p) :
    ∃ (a : K) (r : UV K), a≠0 ∧ D (c a*p)=r*(c a*p) ∧ (sky φ q.t r).natDegree≤1 := by
  let σ := sky φ q.t
  let g := (σ p).leadingCoeff
  let γ := φ ((polar f).coeff 2)
  have nt := h.tests.nt
  have nz : σ p≠0 := (map_ne_zero_iff σ (sky_injective h.toParameter nt)).mpr n
  have ng : g≠0 := leadingCoeff_ne_zero.mpr nz
  have mem : g∈φ.range := sky_mem φ h.mt p (σ p).natDegree
  have u : q.stream g=g*γ := by
    apply mul_left_cancel₀ (pow_ne_zero 2 nt)
    have v := (h.highest d n e).2
    rw [sky_coeff] at v
    exact v.trans (by unfold γ g σ;ring)
  obtain ⟨a,b,z⟩ := h.normalize mem (f:=γ) ⟨_,rfl⟩ ng u
  obtain ⟨r,t⟩ := multiply d.law e b
  have na : φ (C a)≠0 := (map_ne_zero_iff _ h.inj).mpr (C_ne_zero.mpr b)
  have s : (σ (c a*p)).leadingCoeff=φ (C a)*g := by
    rw [map_mul,sky_c,leadingCoeff_mul,leadingCoeff_C]
  have v := mul_ne_zero ((map_ne_zero_iff _ (MvPolynomial.C_injective _ _)).mpr b) n
  obtain ⟨m,l⟩ := h.highest d v t
  refine ⟨a,r,b,t,drop m ?_⟩
  change q.t^2*q.stream (σ (c a*p)).leadingCoeff= (σ r).coeff 2*(σ (c a*p)).leadingCoeff at l
  rw [s,prodD q.law,z,u] at l
  apply mul_right_cancel₀ (mul_ne_zero na ng)
  change (σ r).coeff 2*(φ (C a)*g)=_
  linear_combination -l
end Body.PlanarChart
end
end Three.ZPlane
