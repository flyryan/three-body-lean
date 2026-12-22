import ConeOblique

/-! A quadratic nonzero factor times a polynomial on the transverse
line cannot be affine unless the product is zero. -/
namespace Three.System
noncomputable section
open MvPolynomial
variable {R K : Type} [Field R] [Field K] [CharZero K] {M : System R K} {G : Poly K}

lemma quotient_lines (t : Prime M.kin) {N : Poly K → Poly K} (d : M.Der N)
    (a : N M.kin=0) (l : ∀ i, N (N (M.P.pos i))=0) (w : ∀ i, N (X i)=0)
    {Δ p c : Poly K} (hp : p∈M.H.L)
    (eq : cut M.kin (Δ*p)=cut M.kin c) (high : cut M.kin (N (N Δ))≠0)
    (z : N (N (N Δ))=0) (v : cut M.kin (N (N c))=0) : cut M.kin c=0 := by
  have _i : (Ideal.span {M.kin}).IsPrime := (Ideal.span_singleton_prime t.ne_zero).mpr t
  obtain ⟨Y,g⟩ := project_cut d.law (show M.kin∣N M.kin by rw [a];exact dvd_zero _)
  apply into_closed (A:=hypersurface M.kin)
  intro E _ _ φ inj
  let ψ := φ.comp (cut M.kin)
  let : CharZero E := ⟨by
    intro s n h
    have y : (ψ.comp C) (s:K)=(ψ.comp C) (n:K) := by rw [map_natCast,map_natCast,h]
    exact Nat.cast_injective (R:=K) ((ψ.comp C).injective y)⟩
  let J := atEmbedding g.law inj
  have r : Represents N ψ J := g.rep inj
  have b : ψ p∈J.values := M.H.on_lines r d.dc l w hp
  have e : ψ Δ*ψ p=ψ c := by rw [←map_mul];exact congrArg φ eq
  have k : J.atPair (ψ (N c)) 0 := by
    have m := r (N c)
    rw [show ψ (N (N c))=0 by rw [show ψ=φ.comp (cut M.kin) from rfl,RingHom.comp_apply,v,map_zero]] at m
    exact m
  have q : ψ p=0 := J.low_product (r Δ) (r (N Δ)) (r.fixed z)
    ((map_ne_zero_iff φ inj).mpr high) b e (r c) k
  apply (map_eq_zero_iff φ inj).mp
  change ψ c=0
  rw [←e,q,mul_zero]

variable (M)
lemma N_delta (t : Prime M.kin) (e) :
    cut M.kin (M.normal e e.other (M.normal e e.other (det2 (M.q e) (M.vel e))))≠0 ∧
    M.normal e e.other (M.normal e e.other (M.normal e e.other (det2 (M.q e) (M.vel e))))=0 := by
  have _i : (Ideal.span {M.kin}).IsPrime := (Ideal.span_singleton_prime t.ne_zero).mpr t
  have s := (M.normalDer e e.other).law
  have two : cut M.kin 2≠0 := M.linear_on_cone t.ne_zero (by norm_num)
    (by rw [←map_ofNat (C : K →+* Poly K) 2,totalDegree_C];decide)
  have n := mul_ne_zero (M.entries_cut t.ne_zero e e) (M.entries_cut t.ne_zero e.other e)
  have b := M.beta_cut t.ne_zero e
  have v := mul_ne_zero n (mul_ne_zero n (mul_ne_zero b (M.gram_cut e)))
  simp only [det2,sq,s.sub,prodD s,M.Nalpha,M.Ndot,mul_zero,zero_mul,add_zero,sub_zero]
  constructor
  · rw [M.Nlength,M.Nself,mul_dot,dot_mul,transverse_sq]
    simp only [map_mul]
    exact mul_ne_zero (mul_ne_zero two v) b
  rw [M.Nlength,prodD s,dif_two s,dif_sq s,M.NNq,dot_zero];ring

lemma transverse_cone (t : Prime M.kin) (h : ∀ e, M.ConeTest G e) (e) :
    cut M.kin (M.oblique e G)=0 := by
  have _i : (Ideal.span {M.kin}).IsPrime := (Ideal.span_singleton_prime t.ne_zero).mpr t
  let r := e.other
  have s := M.normalDer e r
  obtain ⟨p,hp,eq⟩ := (h e).2
  have k : M.normal e r M.kin=0 := by simp [normal,shear,M.Qkin]
  have w := M.N_delta t e
  have y := quotient_lines t s k (M.normal_pos e r) (M.normal_vel e r) hp eq w.1 w.2
    (by
      simp only [prodD s.law,M.Nalpha,zero_mul,zero_add,map_mul,
        M.normal_twice (fun e => (h e).1),mul_zero])
  rw [map_mul] at y
  exact (mul_eq_zero.mp y).resolve_left (M.alpha_cut t.ne_zero e)

lemma direction_cone (t : Prime M.kin) (h : ∀ e, M.ConeTest G e) (e r) :
    cut M.kin ((M.vel e ⋆₃ M.vel e)*M.slant e r G)=
    cut M.kin ((M.vel e ⋆₃ M.vel r)*M.tilt e G) := by
  have _i : (Ideal.span {M.kin}).IsPrime := (Ideal.span_singleton_prime t.ne_zero).mpr t
  have z := M.shear_zero r (M.transverse_cone t h e)
  rw [M.oblique_shear (fun a => (h a).1),map_mul,map_sub] at z
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (M.entries_cut t.ne_zero r e))

#print axioms direction_cone
end
end Three.System
