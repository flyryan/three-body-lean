import PulseDomain

/-! Work in an algebraically closed field over the whole cone.
Injectivity is needed on the cone ring only. All three relative
distance quadratics still have nonzero leading coefficient and
nonzero discriminant. -/
namespace Three
noncomputable section
open MvPolynomial

lemma Projected.vec {A B : Type} [CommRing A] [CommRing B] {π : A →+* B}
    {D : A → A} {Y : B → B} (l : Projected π D Y)
    {x u : V A} (h : D ∘ x=u) : Y ∘ (π ∘ x)=π ∘ u := by
  subst u
  exact funext fun i => l.agree (x i)

lemma Projected.stationary {A B : Type} [CommRing A] [CommRing B] {π : A →+* B}
    {D : A → A} {Y : B → B} (l : Projected π D Y)
    {x : V A} (h : D ∘ x=0) : Y ∘ (π ∘ x)=0 := by
  rw [l.vec h]
  exact funext fun _ => map_zero π

namespace System
variable {R K : Type} [Field R] [Field K] [CharZero K] {M : System R K}
    {p W : Poly K} {e : Edge} {Y : hypersurface M.kin → hypersurface M.kin}

lemma cone_regular_edge {E : Type} [Field E] {ψ : Poly K →+* E}
    (ker : ∀ p, ψ p=0 → cut M.kin p=0) (t : M.kin≠0) (e : Edge) :
    Good (ψ ∘ M.q e) (ψ ∘ M.vel e) := by
  obtain ⟨a,b⟩ := M.edge_pencils e
  have v := M.velocity e
  have nz : ψ (M.vel e ⋆₃ M.vel e)≠0 :=
    fun z => a.nonzero M.weight_kin t (deg_dot v.degree v.degree) (ker _ z)
  have nd : ψ (discPoly (M.edge e) (M.vel e))≠0 :=
    fun z => b.nonzero M.weight_kin t (disc_deg v _) (ker _ z)
  rw [map_dot] at nz
  change Good ((ψ.comp C) ∘ M.edge e) (ψ ∘ M.vel e)
  refine ⟨?_,nz,?_⟩
  · rw [←map_dot]
    exact (map_ne_zero_iff (ψ.comp C) (ψ.comp C).injective).mpr (M.edge_nz e)
  · rw [discPoly,map_sub,map_mul,map_pow,map_dot ψ (M.vel e) (M.vel e),
      map_dot ψ (coeffs _) (M.vel e),map_coeffs] at nd
    intro bad
    apply nd
    rw [←map_dot (ψ.comp C) (M.edge e) (M.edge e),mul_comm ((ψ ∘ M.vel e) ⋆₃ (ψ ∘ M.vel e))] at bad
    exact sub_eq_zero.mpr (sub_eq_zero.mp bad).symm

omit [CharZero K] in
lemma OnPulse.quotient (l : Projected (cut M.kin) M.D Y) (f : M.OnPulse e W p) :
    Pulse Y ((cut M.kin ∘ M.q e) ⋆₃ (cut M.kin ∘ M.q e))
      ((cut M.kin ∘ M.q e) ⋆₃ (cut M.kin ∘ M.vel e)) (cut M.kin W) (cut M.kin p) := by
  unfold OnPulse at f
  rw [map_sub,map_mul,map_mul,map_dot,map_dot,←l.agree] at f
  exact f

lemma OnPulse.line (t : Prime M.kin)
    (f : M.OnPulse e W p) (u : p∈scaled M.H.L)
    (degree : cut M.kin (M.D (M.D (M.D W)))=0) :
    cut M.kin (M.D (M.D W))=0 ∧ cut M.kin (M.D (M.D p))=0 := by
  have _i : (Ideal.span {M.kin}).IsPrime := (Ideal.span_singleton_prime t.ne_zero).mpr t
  obtain ⟨Y,l⟩ := project_cut M.law (show M.kin∣M.D M.kin by rw [M.stream_kin];exact dvd_zero _)
  apply into_closed (A:=hypersurface M.kin)
  intro E _ _ φ inj
  let ψ := φ.comp (cut M.kin)
  let : CharZero E := ⟨by
    intro s n h
    have g : (ψ.comp C) (s:K)=(ψ.comp C) (n:K) := by rw [map_natCast,map_natCast,h]
    exact Nat.cast_injective (R:=K) ((ψ.comp C).injective g)⟩
  have good := cone_regular_edge (M:=M) (ψ:=ψ)
    (fun x h => (map_eq_zero_iff φ inj).mp h) t.ne_zero e
  have r := l.rep inj
  have lp := M.H.scaled_lines r M.free M.dc u
  have lp' := M.H.scaled_lines r M.free M.dc
    (M.H.scaled_closed M.free M.dc (M.H.scaled_closed M.free M.dc u))
  rw [←l.agree,←l.agree,←l.agree] at degree
  rw [←l.agree,←l.agree,←l.agree,←l.agree]
  refine (f.quotient l).at_domain l.law (atEmbedding_values l.law inj) inj
    (l.vec (M.dq e)) (l.stationary (M.dv e)) good lp ?_ degree
  rw [l.agree,l.agree]
  exact lp'

#print axioms OnPulse.line
end System
end
end Three
