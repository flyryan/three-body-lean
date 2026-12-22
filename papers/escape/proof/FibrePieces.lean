import FibreClassification

/-! Match ordinary Cartesian components to the components in
the position algebra with the distances adjoined. The equality
on real points uses the prescribed physical value of the energy. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial Restriction
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {Q : Ideal CartesianRing}

def cartPiece (S : Set Snapshot) (Q : Ideal CartesianRing) : Set Snapshot :=
  {r∈S | ∀ f∈Q, eval (cartVars r) f=0}

lemma cartPiece_sub (a : S ⊆ m.shell h ℓ) (Q) : cartPiece S Q ⊆ m.shell h ℓ :=
  fun _ k => a k.1

lemma piece_lift (a : S ⊆ m.shell h ℓ) (q : Q∈(cartEquations S).minimalPrimes) :
    ∃ P∈(equationsOf S).minimalPrimes, P.comap cartIn=Q ∧
      piece S P=cartPiece S Q := by
  have b : ∀ r∈S, m.Valid r := fun _ k => (a k).1
  rw [cart_comap b] at q
  obtain ⟨P,p,r⟩ := Ideal.exists_minimalPrimes_comap_eq _ _ q
  refine ⟨P,p,r,?_⟩
  ext x
  constructor
  · rintro ⟨k,z⟩
    refine ⟨k,?_⟩
    intro f t
    rw [←read_cart (b x k),RingHom.comp_apply]
    exact z (show f∈P.comap cartIn by rwa [r])
  · rintro ⟨k,z⟩
    refine ⟨k,energy_lift (p.1.2 (joint_le.mp (level_below a)).1)
      (b x k) (a k).2.1 ?_⟩
    rwa [r]

theorem cartPiece_equations (a : S ⊆ m.shell h ℓ)
    (q : Q∈(cartEquations S).minimalPrimes) : cartEquations (cartPiece S Q)=Q := by
  obtain ⟨P,p,r,t⟩ := piece_lift a q
  rw [cart_comap (S:=cartPiece S Q) (fun _ g => (a g.1).1),←t,piece_equations p,r]

end
end Three.RealPhase.Data
