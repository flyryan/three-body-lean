import PlaneRay

/-! Multiplicities included, every invariant polynomial in the
projective parameter is fixed up to scale by all distance signs. -/
namespace Three.ZPlane.Body
noncomputable section
open Polynomial SquareClasses
variable {K E : Type*} [Field K] [Field E] [CharZero K]
  {P : Body K} {S : Subring K} {D : K[X] → K[X]} {σ : K →+* K}
  {p : K[X]} (M : P.Model S) (d : P.Flow S D) (s : P.Fixed S σ)
include M d s

lemma Flow.moved [CharZero E] (hp : Prime p) (w : p∣D p) (φ : K[X] →+* E)
    (ker : ∀ r, φ r=0 ↔ p∣r) (bad : ¬p∣Polynomial.map σ p) : False := by
  obtain ⟨F,f,l⟩ := d.extend ker w
  let j := φ.comp C
  let Q := P.map j
  let J := track f
  have g := M.good.map j
  have r := d.ray M f l
  have c := (Avoid.moved hp ker bad).clear M s
  have t : Indep J.ratios Q.ρ := (r.cuts g c).seven
  have a (i) : j (σ (P.ρ i))*j (σ (P.ρ i))=Q.ρ i*Q.ρ i := by
    rw [←map_mul,s.sq M i]
    exact map_mul j _ _
  obtain ⟨T,hT,sub,ha,hb,hc⟩ := sign_pairs (field_ratios J) t
    (x:=Q.ρ 0) (y:=Q.ρ 1) (z:=Q.ρ 2) rfl rfl rfl (a 0) (a 1) (a 2)
  let m := j.prod (j.comp σ)
  let L := T.comap m
  have base : S ≤ L := by
    intro x hx
    have b : F (j x)=0 := by rw [show j x=φ (C x) from rfl,l,d.base x hx,map_zero]
    exact sub ⟨J.fixed_ratio (x:=j x) b,congrArg j (s.base x hx).symm⟩
  obtain ⟨x,y,z,w'⟩ := r.positions
  have inc : P.Inside S L :=
    ⟨base,sub ⟨x,congrArg j s.x.symm⟩,sub ⟨y,congrArg j s.r.symm⟩,
      sub ⟨z,congrArg j s.y.symm⟩,sub ⟨w',congrArg j s.d.symm⟩,comap_field hT m⟩
  have roots (i) : P.ρ i∈L := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have all := M.generate L inc roots
  have v : (φ X,φ X)∈T := sub ⟨J.fixed_ratio (x:=φ X) r.dz,rfl⟩
  have rel (u : K[X]) : (φ u,φ (Polynomial.map σ u))∈T := by
    induction u using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [Polynomial.map_add,map_add,map_add]
      exact T.add_mem ha hb
    | monomial n a =>
      rw [←C_mul_X_pow_eq_monomial,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,
        map_mul,map_mul,map_pow]
      exact T.mul_mem (show (φ (C a),φ (C (σ a)))∈T from all a) (T.pow_mem v n)
  exact bad ((ker _).mp (zero_snd hT (rel p) ((ker p).mpr (dvd_refl _))))

lemma Flow.prime (hp : Prime p) (w : p∣D p) : p∣Polynomial.map σ p := by
  let I : Ideal K[X] := Ideal.span {p}
  let : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let Q := K[X] ⧸ I
  let E := FractionRing Q
  let φ : K[X] →+* E := (algebraMap Q E).comp (Ideal.Quotient.mk I)
  let : CharZero E := ⟨by
    intro m n e
    have g : (φ.comp C) (m:K)=(φ.comp C) (n:K) := by rw [map_natCast,map_natCast,e]
    exact Nat.cast_injective (R:=K) ((φ.comp C).injective g)⟩
  have ker (u : K[X]) : φ u=0 ↔ p∣u := by
    rw [show φ u=algebraMap Q E (Ideal.Quotient.mk I u) from rfl,
      map_eq_zero_iff _ (IsFractionRing.injective Q E),Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton
  exact Classical.byContradiction (d.moved M s hp w φ ker)

theorem Flow.fixed (st : p∣D p) : p∣Polynomial.map σ p :=
  stable_map (S:=mapRingHom σ) d.law (fun _ pr stable => d.prime M s pr stable) p st

end
end Three.ZPlane.Body
