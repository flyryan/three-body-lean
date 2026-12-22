import IsoJetsOrder

/-! Positive root values select the same branch at every finite order. -/
namespace Three.IsoJets
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Symmetry
variable {A : Type} [CommRing A] {D : A → A} {P : Ideal A} {n : ℕ} {x y : A}


variable {m : Data} {r : Snapshot} {t : Edge}
abbrev germs (m : Data) (r : Snapshot) (n : ℕ) :=
  order m.law (RingHom.ker (observe (relative r))) n

abbrev evaluate (m : Data) (r : Snapshot) (n : ℕ) := Ideal.Quotient.mk (germs m r n)

lemma read_zero {f : Phase} : evaluate m r n f=0 ↔ f∈germs m r n :=
  Ideal.Quotient.eq_zero_iff_mem

lemma read_equal {f g : Phase} : evaluate m r n f=evaluate m r n g ↔ f-g∈germs m r n := by
  rw [←sub_eq_zero,←map_sub,read_zero]

lemma square_eq {f g : Phase} (o : observe (relative r) (f+g)≠0)
    (e : evaluate m r n (f^2)=evaluate m r n (g^2)) :
    evaluate m r n f=evaluate m r n g := by
  rw [read_equal] at e ⊢
  apply cancel (RingHom.ker_isPrime _) (show f+g∉RingHom.ker (observe (relative r)) from o)
  rw [←sq_sub_sq]
  exact e

lemma norm_difference (t : Edge) :
    (rootVar (Axial.left t))^2-(rootVar (Axial.right t))^2 =
      if t=.z then B t position ⋆₃ Axial.H t position else -(B t position ⋆₃ Axial.H t position) := by
  rw [sq,sq,root_square,root_square,←position_edge,←position_edge]
  cases t <;> simp only [Axial.left,Axial.right,B,Axial.H,sides,add_dot,dot_add,dot_sub,
    dot_comm (position ∘ Sum.inr) (position ∘ Sum.inl),reduceCtorEq,↓reduceIte] <;> ring

lemma same (v : m.Valid r) (b : evaluate m r n (B t position ⋆₃ Axial.H t position)=0) :
    evaluate m r n (rootVar (Axial.left t))=evaluate m r n (rootVar (Axial.right t)) := by
  apply square_eq
  · rw [map_add,Jacobi.root_value v,Jacobi.root_value v]
    exact (add_pos (Place.positive v _) (Place.positive v _)).ne'
  rw [←sub_eq_zero,←map_sub,norm_difference]
  split
  · exact b
  rw [map_neg,b,neg_zero]

lemma reciprocal {R : Type} [CommRing R] (φ : Phase →+* R)
    (e : φ (rootVar (Axial.left t))=φ (rootVar (Axial.right t))) :
    φ (invVar (Axial.left t))=φ (invVar (Axial.right t)) := by
  apply ((root_unit (Axial.left t)).map φ).mul_left_cancel
  rw [←map_mul,inverses,e,←map_mul,inverses]

end
end Three.IsoJets
