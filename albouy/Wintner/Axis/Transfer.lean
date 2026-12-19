module

public import Axis.Pair

@[expose] public section
noncomputable section
namespace Axis
open Four Finset
variable {F ι : Type} [Field F] [CharZero F] {D : Derivation ℤ F F}

variable {S : Finset ι} {x d w : ι → F} {i j : ι}
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {φ : F →+* E} {J : E}

omit [CharZero F] in
theorem push {S : Finset ι} {X d w : ι → F} (φ : F →+* E)
    (g : ∑ i∈S, lineWeight w d X i=0) :
    ∑ i∈S, lineWeight (φ ∘ w) (φ ∘ d) (φ ∘ X) i=0 := by
  simpa only [lineWeight,Function.comp_apply,map_sum,map_div₀,map_mul,map_pow,map_zero]
    using congrArg φ g

omit [CharZero F] in
theorem Span.push {A C : ι → F}
    (u : Span (still D) S x d w i j A C) (m : ∀ r∈still D, φ r ∈ B) (J : E) :
    Span B S (fun k => J*φ (x k)) (φ ∘ d) (φ ∘ w) i j (φ ∘ A) (φ ∘ C) := by
  refine ⟨fun k l => m _ (u.fixed₁ k l),fun k l => m _ (u.fixed₂ k l),?_,
    Axis.push φ u.left,Axis.push φ u.right⟩
  intro k l
  rw [u.repr k l,map_add,map_mul,map_mul,Function.comp_apply,Function.comp_apply];ring

theorem Sheet.pole (u : Sheet D S x d w)
    (h : Zone v B) (m : ∀ r∈still D, φ r ∈ B) (n : ∃ i∈S, v (φ (d i))<1) (b : J^2= -1) :
    Pole v B S (fun k => J*φ (x k)) (φ ∘ d) (φ ∘ w) (J*φ (∑ i∈S,w i *x i /d i)) := by
  have z : J∈B := h.square_mem (by rw [b];exact B.neg_mem B.one_mem)
  refine ⟨h,B.mul_mem z (m _ u.support),(fun i hi => m _ (u.fixed i hi)),
    (fun i hi => (map_ne_zero_iff φ φ.injective).mpr (u.nz i hi)),?_,
    (fun i hi => (map_ne_zero_iff φ φ.injective).mpr (u.apart i hi)),?_,u.size,n,?_,?_,?_,?_⟩
  · intro k l
    rw [Function.comp_apply,←map_pow,u.roots k l,map_add,map_one,map_pow,mul_pow,b]
    ring
  · intro i p j q e
    apply u.points p q
    apply φ.injective
    dsimp only at e ⊢
    rw [mul_pow,mul_pow,b,neg_one_mul,neg_one_mul,neg_inj,←map_pow,←map_pow] at e
    exact e
  · exact u.few Γ (v.comap φ) (fun r b' d' =>
      h.fixed (m r b') ((map_ne_zero_iff _ φ.injective).mpr d'))
  · rw [map_sum,mul_sum]
    apply sum_congr rfl
    intro k _
    rw [map_div₀,map_mul,Function.comp_apply,Function.comp_apply];ring
  · have e : ∑ i∈S, lineWeight (φ ∘ w) (φ ∘ d) (fun k => J*φ (x k)) i =
        J*∑ i∈S, lineWeight (φ ∘ w) (φ ∘ d) (φ ∘ x) i := by
      rw [mul_sum]
      apply sum_congr rfl;intro r _
      unfold lineWeight; simp only [Function.comp_apply];ring
    rw [e,push φ u.f,mul_zero]
  · intro i p j q e l k
    obtain ⟨a,c,s⟩ := u.basis p q (u.distinct h m p q e l k)
    exact ⟨_,_,s.push m J⟩

theorem Sheet.exclude (u : Sheet D S x d w) (p : i∈S) : D (x i)=0 := by
  by_contra bad
  let E := AlgebraicClosure F
  let φ := algebraMap F E
  obtain ⟨U,B,k,m,l⟩ := small_at D (next_root (u.roots i p) bad) E φ
  obtain ⟨J,q⟩ := IsAlgClosed.exists_pow_nat_eq (-1:E) zero_lt_two
  exact (u.pole k.zone m ⟨i,p,l⟩ q).impossible
end Axis
