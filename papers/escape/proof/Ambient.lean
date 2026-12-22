import Fixed

/-! Independence of squared distances over rational position coefficients.
Use the generic free line, where no velocity relation at all is imposed. -/
namespace Three
noncomputable section
open SquareClasses MvPolynomial

universe u
variable {K : Type u} {E : Type*} [Field K] [Field E]

lemma restrict_seven {B : Subring K} {T : Subring E} (φ : K →+* E)
    (incl : ∀ t ∈ B, φ t ∈ T)
    {a b c : K} (ma : a∈B) (mb : b∈B) (mc : c∈B)
    (s : Seven T (φ a) (φ b) (φ c)) : Seven B a b c := by
  have lift {q : K} (n : ¬Sq T (φ q)) : ¬Sq B q := by
    rintro ⟨r,hr,rfl⟩
    exact n ⟨_,incl _ hr,map_mul φ _ _⟩
  exact ⟨ma,mb,mc,lift s.na,lift s.nb,lift s.nc,lift (by rw [map_mul];exact s.ba),
    lift (by rw [map_mul];exact s.ca),lift (by rw [map_mul];exact s.cb),
    lift (by rw [map_mul,map_mul];exact s.cba)⟩

lemma dot_mem {B : Subring K} {x : V K} (h : ∀ i, x i∈B) : x ⋆₃ x∈B :=
  B.add_mem (B.add_mem (B.mul_mem (h 0) (h 0)) (B.mul_mem (h 1) (h 1)))
    (B.mul_mem (h 2) (h 2))

lemma generic_good [CharZero K] (ψ : Poly K →+* E) (inj : Function.Injective ψ)
    {p : V (Poly K)} (v : Velocity p) {x : V K} {r : K}
    (rho : r*r=x ⋆₃ x) (nx : x ⋆₃ x≠0) :
    Good ((ψ.comp C) ∘ x) (ψ ∘ p) := by
  obtain ⟨u,w,k,a,b⟩ := tests v rho nx
  have nq : p ⋆₃ p ≠ 0 := by
    intro e
    exact a.1 (a.2.2.1.symm.trans (by rw [e,map_zero]))
  have nd : discPoly x p≠0 := by
    intro e
    exact b.1 (b.2.2.1.symm.trans (by rw [e,map_zero]))
  refine ⟨?_,?_,?_⟩
  · rw [←map_dot]
    exact (map_ne_zero_iff (ψ.comp C) (ψ.comp C).injective).mpr nx
  · rw [←map_dot]
    exact (map_ne_zero_iff ψ inj).mpr nq
  · have n := (map_ne_zero_iff ψ inj).mpr nd
    rw [discPoly,map_sub,map_mul,map_pow,map_dot ψ p p,map_dot ψ (coeffs x) p,map_coeffs] at n
    intro bad
    apply n
    rw [←map_dot (ψ.comp C) x x,mul_comm ((ψ ∘ p) ⋆₃ (ψ ∘ p))] at bad
    exact sub_eq_zero.mpr (sub_eq_zero.mp bad).symm

lemma ambient_seven [CharZero K] [CharZero E] [IsAlgClosed E]
    {P : Cover K} {D : Poly K → Poly K} (d : Free D P.x P.y)
    (ψ : Poly K →+* E) (inj : Function.Injective ψ) :
    ∃ J : Jet E, (∀ q, J.atPair (ψ q) (ψ (D q))) ∧
      Seven J.ratios (ψ (C (P.a*P.a))) (ψ (C (P.b*P.b))) (ψ (C (P.c*P.c))) := by
  have ker (q) : ψ q=0 ↔ (0 : Poly K)∣q := by rw [map_eq_zero_iff ψ inj,zero_dvd_iff]
  have stable : (0 : Poly K) ∣ D 0 := by rw [d.rule.zero]
  have f := free_frame ker d stable P.xy
  have nx := generic_good ψ inj vel_left P.ax P.nx
  have ny := generic_good ψ inj vel_right P.byy P.ny
  have nz := generic_good ψ inj vel_sum P.cz P.nz
  rw [map_addv,map_addv] at nz
  refine ⟨quotientJet ker d stable,fun q => ⟨q,rfl,rfl⟩,?_⟩
  have s := seven_on_frame f nx ny nz
  rw [P.ax,P.byy,P.cz]
  change Seven _ ((ψ.comp C) (P.x ⋆₃ P.x)) ((ψ.comp C) (P.y ⋆₃ P.y))
    ((ψ.comp C) ((P.x+P.y) ⋆₃ (P.x+P.y)))
  rw [map_dot,map_dot,map_dot,map_addv]
  exact s

/-- A rational expression is recognized by its image under every
free derivative graph. This form avoids choosing a rational-function
representation of its coefficients. -/
def Represented (D : Poly K → Poly K) (B : Subring K) : Prop :=
  ∀ {F : Type u} [Field F] (ψ : Poly K →+* F) (J : Jet F),
    (∀ q, J.atPair (ψ q) (ψ (D q))) → ∀ t ∈ B, ψ (C t) ∈ J.ratios

theorem ambient_independent [CharZero K] {P : Cover K} {D : Poly K → Poly K}
    (d : Free D P.x P.y) {B : Subring K} (h : Holds P B) (rep : Represented D B) :
    Independent P B := by
  let H := FractionRing (Poly K)
  let F := AlgebraicClosure H
  let ψ : Poly K →+* F := (algebraMap H F).comp (algebraMap (Poly K) H)
  have inj : Function.Injective ψ :=
    (algebraMap H F).injective.comp (IsFractionRing.injective (Poly K) H)
  let : CharZero F := ⟨by
    intro m n e
    have g : (ψ.comp C) (m:K)=(ψ.comp C) (n:K) := by rw [map_natCast,map_natCast,e]
    exact Nat.cast_injective (R:=K) ((ψ.comp C).injective g)⟩
  obtain ⟨J,j,s⟩ := ambient_seven d ψ inj
  apply restrict_seven (ψ.comp C) (rep ψ J j) _ _ _ s
  · rw [P.ax];exact dot_mem h.hx
  · rw [P.byy];exact dot_mem h.hy
  · rw [P.cz];exact dot_mem (fun i => B.add_mem (h.hx i) (h.hy i))

#print axioms ambient_independent
end
end Three
