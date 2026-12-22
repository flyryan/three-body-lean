import ObliqueChart

/-! Normalize a repeated or simple polynomial factor by one scalar in the position field. -/
namespace Three.Oblique
noncomputable section
open ZPlane ZPlane.Body Charted Polynomial ZPlane.UV
variable {K E : Type*} [Field K] [Field E] [CharZero K]
    {k : Type*} [Field k] {ι : k →+* K} {P : Body K} {φ : K[X] →+* E} {q : Coordinates E}
    {D : UV K → UV K} {w : K} (h : P.PlanarChart ι.range φ q) (d : Newton P ι.range w D)
include h d


lemma highest {p f : UV K} (n : p≠0) (e : D p=f*p) :
    (sky φ q.t f).natDegree≤2 ∧ q.t^2*q.stream (sky φ q.t p).leadingCoeff=
      (sky φ q.t f).coeff 2*(sky φ q.t p).leadingCoeff := by
  have nz := (map_ne_zero_iff _ (sky_injective h.toParameter h.tests.nt)).mpr n
  exact Oblique.top_mult (P.map (φ.comp C)) q ((φ.comp C) w) nz (by rw [←scaled h d,e,map_mul])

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
    have v := (highest h d n e).2
    rw [sky_coeff] at v
    exact v.trans (by unfold γ g σ;ring)
  obtain ⟨a,b,z⟩ := h.normalize mem (f:=γ) ⟨_,rfl⟩ ng u
  obtain ⟨r,t⟩ := multiply d.law e b
  have na : φ (C a)≠0 := (map_ne_zero_iff _ h.inj).mpr (C_ne_zero.mpr b)
  have s : (σ (c a*p)).leadingCoeff=φ (C a)*g := by
    rw [map_mul,sky_c,leadingCoeff_mul,leadingCoeff_C]
  have v := mul_ne_zero ((map_ne_zero_iff _ (MvPolynomial.C_injective _ _)).mpr b) n
  obtain ⟨m,l⟩ := highest h d v t
  refine ⟨a,r,b,t,drop m ?_⟩
  change q.t^2*q.stream (σ (c a*p)).leadingCoeff= (σ r).coeff 2*(σ (c a*p)).leadingCoeff at l
  rw [s,prodD q.law,z,u] at l
  apply mul_right_cancel₀ (mul_ne_zero na ng)
  change (σ r).coeff 2*(φ (C a)*g)=_
  linear_combination -l

end
end Three.Oblique
