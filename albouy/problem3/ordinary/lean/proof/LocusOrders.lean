import LocusGenerators

/-! Testing divisibility of coordinate derivatives on generators. -/
namespace Three.Locus
noncomputable section
open ZPlane ZPlane.Body SquareClasses LogPole
variable {E : Type*} [Field E] {D : E → E} {S T : Subring E}
  {u v x y f a b c z t : E}
variable {L : Type*} [Field L] {δ : L → L} {R : Subring L} {φ : E →+* L} {v w : L}


def order (φ : E →+* L) (R : Subring L) (w : L) (d : Law δ) : Subring E where
  carrier := {x | φ x∈R ∧ Multiple R w (δ (φ x))}
  zero_mem' := by
    change φ 0∈R ∧ Multiple R w _
    rw [map_zero,d.zero]
    exact ⟨R.zero_mem,0,R.zero_mem,(mul_zero _).symm⟩
  one_mem' := by
    change φ 1∈R ∧ Multiple R w _
    rw [map_one,d.one]
    exact ⟨R.one_mem,0,R.zero_mem,(mul_zero _).symm⟩
  add_mem' := by
    rintro x y ⟨u,a,h,b⟩ ⟨v,c,j,e⟩
    change φ (x+y)∈R ∧ Multiple R w (δ (φ (x+y)))
    rw [map_add,d.add,b,e]
    exact ⟨R.add_mem u v,_,R.add_mem h j,(mul_add _ _ _).symm⟩
  neg_mem' := by
    rintro x ⟨u,a,h,b⟩
    change φ (-x)∈R ∧ Multiple R w (δ (φ (-x)))
    rw [map_neg,d.neg,b]
    exact ⟨R.neg_mem u,_,R.neg_mem h,(mul_neg _ _).symm⟩
  mul_mem' := by
    rintro x y ⟨u,a,h,b⟩ ⟨v,c,j,e⟩
    change φ (x*y)∈R ∧ Multiple R w (δ (φ (x*y)))
    rw [map_mul,prodD d,b,e]
    exact ⟨R.mul_mem u v,_,R.add_mem (R.mul_mem h v) (R.mul_mem u j),by ring⟩

lemma order_inverse (d : Law δ) (z : x≠0) (a : x∈order φ R w d) (b : φ x⁻¹∈R) :
    x⁻¹∈order φ R w d := by
  obtain ⟨c,u,r,e⟩ := a
  have h := prodD d (φ x) (φ x⁻¹)
  rw [←map_mul,mul_inv_cancel₀ z,map_one,d.one,e] at h
  refine ⟨b,_,R.neg_mem (R.mul_mem r (R.mul_mem b b)),?_⟩
  have k : φ x*φ x⁻¹=1 := by rw [←map_mul,mul_inv_cancel₀ z,map_one]
  linear_combination -φ x⁻¹*h-δ (φ x⁻¹)*k

lemma order_weak (d : Law δ) (a : x∈order φ R w d) (b : Multiple R v w) :
    x∈order φ R v d := by
  obtain ⟨m,y,l,h⟩ := a
  exact ⟨m,by rw [h];exact b.times l⟩

end
end Three.Locus
