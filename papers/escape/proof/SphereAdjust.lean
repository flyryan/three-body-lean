import SphereNormal

/-! Extend a zero-angular variation at a real point to general positions in the same plane. -/
namespace Three.Sphere
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {E : Type} [Field E] {φ : Phase →+* E} {Z D F : E → E}
  {g : ℝ →+* E} {Q U V₁ W A : Idx → E} {a b : E}
  {N : V E} {e : V ℝ} {u : Triple} {κ : Link g (RingHom.id ℝ)}


lemma spinScale (m : Data) (g : ℝ →+* E) (Q W : Idx → E) (a : E) :
    spin m g Q (a • W)=a • spin m g Q W := by
  simpa only [zeroSpin,zero_add] using spin_change m g Q 0 W a

lemma ratio {b c : V E} {j : Fin 3} (n : N ⋆₃ N≠0)
    (d : N ×₃ b=0) (a : N ×₃ c=0) (v : c j≠0) :
    b=(b j/c j) • c := by
  obtain ⟨x,rfl⟩ := Symmetry.Gram.Coordinates.proportional d n
  obtain ⟨y,rfl⟩ := Symmetry.Gram.Coordinates.proportional a n
  rw [smul_smul]
  congr 1
  change x=x*N j/(y*N j)*y
  change y*N j≠0 at v
  rw [div_mul_eq_mul_div,eq_div_iff v]
  ring

lemma adjust (d : N ⋆₃ N≠0) (h : Flat N Q) (v : Flat N A) (b : Flat N W)
    (k : κ.vec Q x) (i : κ.vec A y) {u : Point} (j : κ.vec W u)
    (l : spin m (RingHom.id ℝ) x y≠0) (z : spin m (RingHom.id ℝ) x u=0) :
    ∃ T, spin m g Q T=0 ∧ κ.vec T u := by
  obtain ⟨a,r⟩ := Function.ne_iff.mp l
  have e : spin m (RingHom.id ℝ) x y a≠0 := r
  have f := angularMap m κ k i a
  have t := angularMap m κ k j a
  rw [z,Pi.zero_apply] at t
  have p := κ.div t f e
  rw [zero_div] at p
  have q := κ.difference j (κ.scale p i)
  rw [zero_smul,sub_zero] at q
  refine ⟨_,?_,q⟩
  rw [spinSub,spinScale]
  exact sub_eq_zero.mpr (ratio d (flatSpin m g h b) (flatSpin m g h v) (κ.nz f e))

end
end Three.Sphere
