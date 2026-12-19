import Length

/-! A nondegenerate squared distance forces cancellation of the
quadratic term and a polynomial divisibility condition. -/
namespace Three
noncomputable section
variable {R K E : Type*} [Field R] [Field K] [Field E]
  {D : Poly K → Poly K} {P : Cover K} {x u : V (Poly K)}
  {ψ : Poly K →+* E} {J : Jet E} {W p : Poly K}

lemma Represents.vec (r : Represents D ψ J) {x y} (h : D ∘ x=(y : V (Poly K))) :
    J.vec (ψ ∘ x) (ψ ∘ y) := by
  subst y
  exact fun i => r (x i)

lemma Represents.vec_fixed (r : Represents D ψ J) {x : V (Poly K)} (h : D ∘ x=0) :
    J.vec (ψ ∘ x) 0 := fun i => r.fixed (congrFun h i)

section field
open Polynomial

lemma Pulse.low [CharZero E] (r : Represents D ψ J) (inj : Function.Injective ψ)
    (dx : D ∘ x=u) (du : D ∘ u=0)
    (good : Good (ψ ∘ x) (ψ ∘ u))
    (e : Pulse D (x ⋆₃ x) (x ⋆₃ u) W p) (ip : ψ p∈J.ratios)
    (degree : D (D (D W))=0) : D (D W)=0 := by
  apply (map_eq_zero_iff ψ inj).mp
  have q := qmem J (r.vec dx) (r.vec_fixed du)
  refine J.no_second _ q (natDegree_quadratic good.2.1) ip (r p) ?_
    (r W) (r (D W)) (r.fixed degree)
  have a := congrArg ψ (show _ - _ = W from e)
  rw [map_sub,map_mul,map_mul,map_dot,map_dot] at a
  rw [qzero]
  have h (b c : V E) : (derivative (qline b c)).eval 0=2*(b ⋆₃ c) := by
    simp [qline,derivative_pow]
  rw [h]
  linear_combination 2*a

lemma Pulse.affine [CharZero E] [IsAlgClosed E] (r : Represents D ψ J)
    (inj : Function.Injective ψ) (d : Law D)
    (dx : D ∘ x=u) (du : D ∘ u=0) (good : Good (ψ ∘ x) (ψ ∘ u))
    (e : Pulse D (x ⋆₃ x) (x ⋆₃ u) W p) (z : D (D W)=0)
    (ip : ψ (D (D p))∈J.ratios) : D (D p)=0 := by
  have q := qmem J (r.vec dx) (r.vec_fixed du)
  have c := r.fixed (e.square d dx du z)
  rw [map_mul,map_mul,map_mul,map_dot] at c
  have nz : (ψ ∘ x) ⋆₃ (ψ ∘ x)≠0 := good.1
  have m : (ψ ∘ x) ⋆₃ (ψ ∘ x)∈J.ratios := (qzero (ψ ∘ x) (ψ ∘ u) ▸ J.line_ratio q)
  exact (map_eq_zero_iff ψ inj).mp
    ((mul_eq_zero.mp (J.constant_square good q (J.ratios.mul_mem m ip) c)).resolve_left nz)
end field

open MvPolynomial
theorem Chart.single [CharZero K] (H : Chart R K P)
    (d : Free D P.x P.y) (dc : ∀ t∈P.base, D (C t)=0)
    (dx : D ∘ x=u) (du : D ∘ u=0)
    {a : V K} (xa : x=coeffs a) (vel : Velocity u) {t : K}
    (rho : t*t=a ⋆₃ a) (na : a ⋆₃ a≠0)
    (rq : Rigid P (x ⋆₃ x)) (ra : Rigid P (x ⋆₃ u)) (rw' : Rigid P W)
    (e : Pulse D (x ⋆₃ x) (x ⋆₃ u) W p) (degree : D (D (D W))=0) :
    D (D W)=0 ∧ ∃ k∈H.L, det2 x u*k=(x ⋆₃ u)*W-(x ⋆₃ x)*D W := by
  let F := AlgebraicClosure (Fr K)
  let ι := algebraMap (Fr K) F
  let φ := ι.comp (inc K)
  have inj := ι.injective.comp (inc_inj K)
  let : CharZero F := ⟨by
    intro m n e
    have g : (φ.comp C) (m:K)=(φ.comp C) (n:K) := by rw [map_natCast,map_natCast,e]
    exact Nat.cast_injective (R:=K) ((φ.comp C).injective g)⟩
  have good : Good (φ ∘ x) (φ ∘ u) := by
    subst x
    exact generic_good φ inj vel rho na
  let J := lineJet (ψ:=φ) d.rule inj
  have r : Represents D φ J := lineJet_rep _ _
  obtain ⟨k,hk,ek⟩ := H.project d dc rq ra rw' e
  have lp := H.scaled_lines r d dc hk
  have lp' := H.scaled_lines r d dc (H.scaled_closed d dc (H.scaled_closed d dc hk))
  have low := ek.low r inj dx du good lp degree
  have flat := ek.affine r inj d.rule dx du good low lp'
  exact ⟨low,k,H.twice_raw d dc hk flat,ek.identity d.rule dx du flat⟩

#print axioms Chart.single
end
end Three
