import PlacePivot

/-! Prescribe the base length independently of a specialization of two direction vectors. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {E : Type} [Field E] {c : ℝ →+* E} {D F Z : E → E}
  {U V' X Y : V E} {r s a b : E}
  {k : Link c (RingHom.id ℝ)} {u v : ℝ} {W T : V ℝ}


lemma Link.normed {L : Type} [Field L] {g : ℝ →+* L} (k : Link c g) {W : V L} {v : L}
    (i : k.vec X W) (l : k.rel r v) (n : v≠0) :
    k.vec (Place.normed X r) (Place.normed W v) := k.scale (k.inverse l n) i

lemma assign [CharZero E] (d : Delta c D) (a : D r≠0) (e : D ∘ U=0) (b : D ∘ X=0)
    (l : k.vec U W) (p : k.vec X T) (u : ℝ) :
    ∃ K : Link c (RingHom.id ℝ), K.rel r u ∧ K.vec U W ∧ K.vec X T := by
  obtain ⟨F,g,z⟩ := freely d a (c u)
  exact ⟨F.comp k,⟨_,z,k.const u⟩,fun j => ⟨_,g _ (congrFun e j),l j⟩,
    fun j => ⟨_,g _ (congrFun b j),p j⟩⟩

lemma orient [CharZero E] (d : Delta c D) (i : r*r=U ⋆₃ U) (n : r≠0)
    (e : D ∘ U=U) (b : D ∘ X=0)
    (l : k.vec (normed U r) W) (p : k.vec X T) (u : ℝ) :
    ∃ K : Link c (RingHom.id ℝ), K.rel r u ∧ K.vec (normed U r) W ∧ K.vec X T := by
  have f : D ∘ U=(1:E) • U := e.trans (one_smul _ _).symm
  have a := lengthRate d.law n i f
  exact assign d (a.trans_ne (one_mul _ |>.trans_ne n)) (Place.still d.law n a f) b l p u

end
end Three.Place
