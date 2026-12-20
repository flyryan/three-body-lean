import LineTripleSimple

/-! Every finite prime is regular or one of the three controlled simple poles -/
namespace Three.LineTriple
noncomputable section
open ZPlane LinePole LineField LogPole Polynomial Locus
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {z b : K} {H P L : E} {N : ℕ} {c : ℕ → E} {A B F : Ray K}


omit [CharZero K] [CharZero E] in
lemma cycle (φ : K[X] →+* E) (z b : K) (A B F : Ray K) :
    force φ z b A B F = force φ z b B F A := by unfold force; ring

omit [CharZero K] [CharZero E] in
lemma cycle_sum (φ : K[X] →+* E) (z : K) (A B F : Ray K) :
    sum φ z A B F = sum φ z B F A := by unfold sum; ring

variable (t : LineField.Chart φ D Z δ) (g : Good δ z b A B F)
include t g

theorem finite : clean φ D Z (force φ z b A B F) := by
  intro p i
  by_cases v : p ∣ X-C (A.a*z)
  · rw [same φ i v]
    exact .inr ⟨_,cross t g.left g.dz,simple t g⟩
  by_cases w : p ∣ X-C (B.a*z)
  · rw [same φ i w,cycle]
    exact .inr ⟨_,cross t g.mid g.dz,simple t g.next⟩
  by_cases y : p ∣ X-C (F.a*z)
  · rw [same φ i y,cycle,cycle φ z b B F A]
    exact .inr ⟨_,cross t g.right g.dz,simple t g.next.next⟩
  let R := atPrime φ i
  exact .inl (R.add_mem (R.add_mem (R.add_mem (image _ i _)
      (R.mul_mem (image _ i _) (Locus.inverse t.inj i v)))
      (R.mul_mem (image _ i _) (Locus.inverse t.inj i w)))
      (R.mul_mem (image _ i _) (Locus.inverse t.inj i y)))

omit [CharZero K] [CharZero E] in
theorem primitive : D (sum φ z A B F) = -Z (force φ z b A B F) := by
  unfold sum force
  rw [t.dx.add,t.dx.add,t.dy.add,t.dy.add,t.dy.add,
    (paired t g.left g.dz).1,(paired t g.mid g.dz).1,(paired t g.right g.dz).1,
    (t.value b).2,g.db,map_zero,map_zero]
  ring

end
end Three.LineTriple
