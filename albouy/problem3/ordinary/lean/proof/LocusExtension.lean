import LocusOrders

/-! Localizing and taking a square root under scaled differentiation. -/
namespace Three.Locus
noncomputable section
open ZPlane ZPlane.Body SquareClasses LogPole
variable {A : Type*} [CommRing A] {E : Type*} [Field E]
    {i : A →+* E} {p a b q : A} {x y u t : E}
variable {L : Type*} [Field L] {δ : L → L} {R : Subring L} {φ : E →+* L} {v w : L}


lemma order_local (j : Function.Injective i) (h : Prime p) (d : Law δ)
    (g : ∀ x∈atPrime i h, φ x∈R)
    (v : ∀ x, i x∈order φ R w d) : atPrime i h≤order φ R w d :=
  atPrime_le j h v (fun b l => order_inverse d (nz j l) (v b) (g _ (inverse j h l)))

lemma order_square [CharZero L] (d : Law δ) (l : x≠0) (v : φ x∈R)
    (b : (2:L)⁻¹∈R) (q : x*x∈order φ R (w*φ x) d) : x∈order φ R w d := by
  obtain ⟨_,a,r,h⟩ := q
  rw [map_mul,prodD d] at h
  refine ⟨v,_,R.mul_mem r b,?_⟩
  apply mul_right_cancel₀ ((map_ne_zero_iff _ φ.injective).mpr l)
  have s : (2:L)*(2:L)⁻¹=1 := mul_inv_cancel₀ (by norm_num)
  linear_combination (2:L)⁻¹*h-δ (φ x)*φ x*s

lemma order_unit [CharZero L] (d : Law δ) (l : x≠0) (v : φ x∈R)
    (b : (2:L)⁻¹∈R) (m : (φ x)⁻¹∈R)
    (q : x*x∈order φ R w d) : x∈order φ R w d := by
  apply order_square d l v b
  apply order_weak d q
  exact ⟨_,m,(mul_inv_cancel_right₀ ((map_ne_zero_iff _ φ.injective).mpr l) w).symm⟩

lemma stable (j : Function.Injective i) (h : Prime p) {D : E → E} (d : Law D)
    (v : ∀ x, D (i x)∈atPrime i h) : Stable (atPrime i h) D := by
  let S := atPrime i h
  have t := order_local j h (φ:=RingHom.id E) (R:=S) (w:=1) d
    (fun _ m => m) (fun x => ⟨image i h x,_,v x,(one_mul _).symm⟩)
  intro x b
  obtain ⟨_,a,k,g⟩ := t b
  exact (show D x=a by simpa using g).symm ▸ k

end
end Three.Locus
