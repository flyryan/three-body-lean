import PhaseTestFinal

/-! The position field as the common kernel of all variations fixing the positions and the time constants. -/
namespace Three.PhaseBase
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion TurnShape LinePolynomial LineChart Polynomial
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {e : ℝ}
  {F D W : E → E} {x y u v d α β γ P Q R w b T S h : E}
  {z a r : E}


def Vertical (F : E → E) (x y : E) (D : E → E) :=
  Law D ∧ (∀ a,F a=0 → D a=0) ∧ D x=0 ∧ D y=0

def base (F : E → E) (x y : E) : Subfield E where
  carrier := {r | ∀ D, Vertical F x y D → D r=0}
  zero_mem' := fun _ l=>l.1.zero
  one_mem' := fun _ l=>l.1.one
  add_mem' := by
    intro a b ha hb D h
    rw [h.1.add,ha D h,hb D h,add_zero]
  mul_mem' := by
    intro a b ha hb D h
    rw [prodD h.1,ha D h,hb D h,mul_zero,zero_mul,add_zero]
  neg_mem' := by
    intro a ha D h
    rw [h.1.neg,ha D h,neg_zero]
  inv_mem' := by
    intro a ha D h
    by_cases n : a=0
    · rw [n,_root_.inv_zero,h.1.zero]
    rw [LineResidue.inv h.1 n,ha D h,neg_zero,zero_mul]

omit [CharZero E] in
theorem constant (x y : E) (h : F a=0) : a∈base F x y := fun _ l=>l.2.1 _ h

omit [CharZero E] in
theorem left (F : E → E) (x y : E) : x∈base F x y := fun _ l=>l.2.2.1

omit [CharZero E] in
theorem right (F : E → E) (x y : E) : y∈base F x y := fun _ l=>l.2.2.2

theorem fixed (h : AlgebraicOver (base F x y).subtype z) : z∈base F x y :=
  fun D l=>h.fixed l.1 (fun b=>b.property D l)

theorem closed [IsAlgClosed E] (F : E → E) (x y : E) : IsAlgClosed (base F x y) := by
  let K:=base F x y
  apply IsAlgClosed.of_exists_root
  intro p _ h
  obtain ⟨z,b⟩ := IsAlgClosed.exists_eval₂_eq_zero K.subtype p
    (degree_pos_of_irreducible h).ne'
  have m : AlgebraicOver K.subtype z := ⟨p,h.ne_zero,b⟩
  refine ⟨⟨z,fixed m⟩,K.subtype.injective ?_⟩
  rw [map_zero,←eval₂_at_apply]
  exact b

end
end Three.PhaseBase
