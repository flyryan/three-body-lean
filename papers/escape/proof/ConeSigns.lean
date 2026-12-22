import ConeExceptions

/-! Divisors invariant under free streaming on the kinetic cone are
fixed by all automorphisms changing only the distance signs. -/
namespace Three.System
noncomputable section
open MvPolynomial SquareClasses
variable {R K E : Type} [Field R] [Field K] [CharZero K] [Field E] {M : System R K}

lemma cone_moved [IsAlgClosed E] [CharZero E] (t : Prime M.kin)
    {p : Poly K} (stable : cut M.kin p∣cut M.kin (M.D p)) {ψ : Poly K →+* E}
    (ker : PairKernel ψ M.kin p) {σ : K →+* K} (s : Fixes M.P σ)
    (bad : ψ (MvPolynomial.map σ p)≠0) : False := by
  let i := ψ.comp C
  let J := coneJet ker stable
  have frame : PositionFrame J (i ∘ M.P.x) (i ∘ M.P.y) (ψ ∘ left K) (ψ ∘ right K) :=
    cone_frame ker stable
  have nx : Good (i ∘ M.P.x) (ψ ∘ left K) := cone_good t ker s bad .x
  have ny : Good (i ∘ M.P.y) (ψ ∘ right K) := cone_good t ker s bad .y
  have nz : Good (i ∘ (M.P.x+M.P.y)) (ψ ∘ (left K+right K)) := cone_good t ker s bad .z
  rw [map_addv,map_addv] at nz
  have seven := seven_on_positions frame nx ny nz
  have a := mapped_sq i M.P.ax
  have b := mapped_sq i M.P.byy
  have c := mapped_sq i M.P.cz
  have a' := mapped_sq i (Fixes.preserve s.pos M.P.ax)
  have b' := mapped_sq i (Fixes.preserve s.other M.P.byy)
  have c' := mapped_sq i (Fixes.preserve s.both M.P.cz)
  rw [map_addv] at c c'
  obtain ⟨T,t,sub,ha,hb,hc⟩ := sign_pairs (field_ratios J) seven a b c a' b' c'
  let m := i.prod (i.comp σ)
  let B := T.comap m
  have hsub : M.P.base ≤ B := by
    intro z hz
    have e : J.atPair (i z) 0 := ⟨C z,rfl,by simp [M.dc z hz]⟩
    exact sub ⟨J.fixed_ratio e,congrArg i (s.base z hz).symm⟩
  have hx (l) : M.P.x l ∈ B :=
    sub ⟨J.shift_ratio (frame.orbit l) (frame.free l),congrArg i (congrFun s.pos l).symm⟩
  have hy (l) : M.P.y l ∈ B :=
    sub ⟨J.shift_ratio (frame.second l) (frame.other l),congrArg i (congrFun s.other l).symm⟩
  have all := M.P.generated B hsub hx hy ha hb hc (comap_field t m)
  have vel (l : Idx) : ψ (X l) ∈ J.ratios := by
    cases l with
    | inl j => exact J.fixed_ratio (frame.free j)
    | inr j => exact J.fixed_ratio (frame.other j)
  have rel (q : Poly K) : (ψ q, ψ (MvPolynomial.map σ q)) ∈ T := by
    induction q using MvPolynomial.induction_on with
    | C z => rw [map_C];exact all z
    | add q r hq hr =>
      rw [map_add,map_add,map_add]
      exact T.add_mem hq hr
    | mul_X q j hq =>
      rw [map_mul,map_mul,map_X,map_mul]
      exact T.mul_mem hq (show (ψ (X j),ψ (X j)) ∈ T from sub ⟨vel j,rfl⟩)
  exact bad (zero_snd t (rel p) ker.right)

lemma into_closed {A : Type} [CommRing A] [IsDomain A] {P : Prop}
    (k : ∀ (F : Type) [Field F] [IsAlgClosed F] (φ : A →+* F), Function.Injective φ → P) : P := by
  let H := FractionRing A
  let F := AlgebraicClosure H
  exact k F ((algebraMap H F).comp (algebraMap A H))
    ((algebraMap H F).injective.comp (IsFractionRing.injective A H))

theorem cone_prime_fixed (t : Prime M.kin)
    {p : Poly K} (u : Prime (cut M.kin p)) (stable : cut M.kin p∣cut M.kin (M.D p))
    {σ : K →+* K} (s : Fixes M.P σ) : cut M.kin p∣cut M.kin (MvPolynomial.map σ p) := by
  have _i : (Ideal.span {M.kin}).IsPrime := (Ideal.span_singleton_prime t.ne_zero).mpr t
  let I : Ideal (hypersurface M.kin) := Ideal.span {cut M.kin p}
  let : I.IsPrime := (Ideal.span_singleton_prime u.ne_zero).mpr u
  let Q := (hypersurface M.kin) ⧸ I
  apply into_closed (A:=Q)
  intro E _ _ φ inj
  let ψ : Poly K →+* E := φ.comp ((Ideal.Quotient.mk I).comp (cut M.kin))
  let : CharZero E := ⟨by
    intro m n e
    have g : (ψ.comp C) (m:K)=(ψ.comp C) (n:K) := by rw [map_natCast,map_natCast,e]
    exact Nat.cast_injective (R:=K) ((ψ.comp C).injective g)⟩
  have ker : PairKernel ψ M.kin p := by
    intro q
    change φ (Ideal.Quotient.mk I (cut M.kin q))=0 ↔ _
    rw [map_eq_zero_iff φ inj,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton
  apply (ker _).mp
  by_contra bad
  exact cone_moved t stable ker s bad

#print axioms cone_prime_fixed
end
end Three.System
