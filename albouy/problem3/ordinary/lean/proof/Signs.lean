import Tangent
import Tower
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Free prime divisors descend under distance signs

K is the coefficient field, generated over the constants by the
coordinates of two consecutive edges and their three distances.
The no-square-root-of-minus-one condition holds for the physical
coefficient field. The conclusion holds for every symmetry fixing
the constants and Cartesian positions. We do not assume that a
prime remains prime under adjoining roots.
-/

namespace Three
noncomputable section
open MvPolynomial SquareClasses

variable {K : Type*} [Field K]

/-- Algebraic description of the position field. The generation
clause quantifies only over subfields of K written as subrings. -/
structure Cover (K : Type*) [Field K] where
  base : Subring K
  x : V K
  y : V K
  a : K
  b : K
  c : K
  ax : a*a=x ⋆₃ x
  byy : b*b=y ⋆₃ y
  cz : c*c=(x+y) ⋆₃ (x+y)
  nx : x ⋆₃ x≠0
  ny : y ⋆₃ y≠0
  nz : (x+y) ⋆₃ (x+y)≠0
  xy : x ×₃ y≠0
  real : RealRoot K
  generated (B : Subring K) (sub : base ≤ B) (hx : ∀ i, x i ∈ B)
      (hy : ∀ i, y i ∈ B) (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B)
      (field : FieldInside B) : ∀ t : K, t ∈ B

structure Fixes (P : Cover K) (σ : K →+* K) : Prop where
  base (a) : a ∈ P.base → σ a=a
  pos : σ ∘ P.x=P.x
  other : σ ∘ P.y=P.y

lemma Fixes.both {P : Cover K} {σ : K →+* K} (s : Fixes P σ) : σ ∘ (P.x+P.y)=P.x+P.y := by
  funext i
  simp only [Function.comp_apply,Pi.add_apply,map_add,show σ (P.x i)=P.x i from congrFun s.pos i,
    show σ (P.y i)=P.y i from congrFun s.other i]

lemma Fixes.preserve {σ : K →+* K} {x : V K} (hx : σ ∘ x=x)
    {r : K} (e : r*r=x ⋆₃ x) : σ r*σ r=x ⋆₃ x := by
  rw [←map_mul,e,map_dot,hx]

lemma comap_field {A : Type*} [CommRing A] {S : Subring A} (hs : FieldInside S)
    (f : K →+* A) [Nontrivial A] : FieldInside (S.comap f) := by
  intro a ha na
  have n := (map_ne_zero_iff f f.injective).mpr na
  obtain ⟨t,ht,h⟩ := hs (f a) ha n
  have e : f a⁻¹=t := by
    calc
      f a⁻¹ = f a⁻¹*1 := by rw [mul_one]
      _ = f a⁻¹*(f a*t) := by rw [h]
      _ = t := by rw [←mul_assoc,←map_mul,inv_mul_cancel₀ na,map_one,one_mul]
  exact ⟨a⁻¹,show f a⁻¹ ∈ S by rw [e];exact ht,mul_inv_cancel₀ na⟩

section Move
variable {E : Type*} [Field E] [IsAlgClosed E] [CharZero E]

lemma map_addv {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y : V R) :
    f ∘ (x+y)=(f ∘ x)+(f ∘ y) := by funext i;simp

omit [CharZero E] [IsAlgClosed E] in
lemma mapped_sq (i : K →+* E) {x : V K} {r : K} (eq : r*r=x ⋆₃ x) :
    i r*i r=(i ∘ x) ⋆₃ (i ∘ x) := by rw [←map_mul,eq,map_dot]

lemma moved_impossible [CharZero K] {P : Cover K} {D : Poly K → Poly K} (d : Free D P.x P.y)
    (dc : ∀ t ∈ P.base, D (C t)=0)
    {f : Poly K} (stable : f ∣ D f) {ψ : Poly K →+* E}
    (ker : ∀ q, ψ q=0 ↔ f ∣ q)
    {σ : K →+* K} (s : Fixes P σ)
    (bad : ψ (MvPolynomial.map σ f)≠0) : False := by
  let i := ψ.comp C
  let J := quotientJet ker d stable
  have frame : Frame J (i ∘ P.x) (i ∘ P.y) (ψ ∘ left K) (ψ ∘ right K) :=
    free_frame ker d stable P.xy
  have nx := exceptional P.real vel_left P.ax P.nx ψ σ s.pos ker bad
  have ny := exceptional P.real vel_right P.byy P.ny ψ σ s.other ker bad
  have nz := exceptional P.real vel_sum P.cz P.nz ψ σ s.both ker bad
  rw [map_addv,map_addv] at nz
  have seven := seven_on_frame frame nx ny nz
  have a := mapped_sq i P.ax
  have b := mapped_sq i P.byy
  have c := mapped_sq i P.cz
  have a' := mapped_sq i (Fixes.preserve s.pos P.ax)
  have b' := mapped_sq i (Fixes.preserve s.other P.byy)
  have c' := mapped_sq i (Fixes.preserve s.both P.cz)
  rw [map_addv] at c c'
  obtain ⟨T,t,sub,ha,hb,hc⟩ := sign_pairs (field_ratios J) seven a b c a' b' c'
  let m := i.prod (i.comp σ)
  let B := T.comap m
  have hsub : P.base ≤ B := by
    intro z hz
    have e : J.atPair (i z) 0 := ⟨C z,rfl,by simp [dc z hz]⟩
    exact sub ⟨J.fixed_ratio e,congrArg i (s.base z hz).symm⟩
  have hx (l) : P.x l ∈ B :=
    sub ⟨J.shift_ratio (frame.orbit l) (frame.free l),congrArg i (congrFun s.pos l).symm⟩
  have hy (l) : P.y l ∈ B :=
    sub ⟨J.shift_ratio (frame.second l) (frame.other l),congrArg i (congrFun s.other l).symm⟩
  have all := P.generated B hsub hx hy ha hb hc (comap_field t m)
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
  exact bad (zero_snd t (rel f) ((ker f).mpr (dvd_refl f)))
end Move

variable [CharZero K]

/-- No free invariant irreducible velocity divisor over the position
field moves under a distance-sign automorphism. -/
theorem free_prime_fixed {P : Cover K} {D : Poly K → Poly K} (d : Free D P.x P.y)
    (dc : ∀ t ∈ P.base, D (C t)=0)
    {f : Poly K} (prime : Prime f) (stable : f ∣ D f)
    {σ : K →+* K} (s : Fixes P σ) : f ∣ MvPolynomial.map σ f := by
  let I : Ideal (Poly K) := Ideal.span {f}
  let : I.IsPrime := (Ideal.span_singleton_prime prime.ne_zero).mpr prime
  let Q := (Poly K) ⧸ I
  let H := FractionRing Q
  let E := AlgebraicClosure H
  let φ : Q →+* E := (algebraMap H E).comp (algebraMap Q H)
  let ψ : Poly K →+* E := φ.comp (Ideal.Quotient.mk I)
  have inj : Function.Injective φ :=
    (algebraMap H E).injective.comp (IsFractionRing.injective Q H)
  let : CharZero E := ⟨by
    intro m n e
    have g : (ψ.comp C) (m:K)=(ψ.comp C) (n:K) := by rw [map_natCast,map_natCast,e]
    exact Nat.cast_injective (R:=K) ((ψ.comp C).injective g)⟩
  have ker (p : Poly K) : ψ p=0 ↔ f∣p := by
    change φ (Ideal.Quotient.mk I p)=0 ↔ _
    rw [map_eq_zero_iff φ inj,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton
  apply (ker _).mp
  by_contra bad
  exact moved_impossible d dc stable ker s bad

#print axioms free_prime_fixed
end
end Three
