import PlaceAllows

/-! The altitude can turn into any multiple of itself while the oriented base stays fixed. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {E : Type} [Field E] {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {φ : Phase →+* E} {r : Snapshot} {t : Edge} {k : Link (φ.comp sc) (RingHom.id ℝ)}
  {W T : V ℝ}


lemma base2 (φ : Phase →+* E) (t) :
    φ (rootVar t)*φ (rootVar t)=B t (φ ∘ position) ⋆₃ B t (φ ∘ position) := by
  have i : φ ∘ B t position=B t (φ ∘ position) := hom φ t false position
  rw [←map_mul,root_square,map_dot,←position_edge]
  exact congrArg₂ dot3 i i

lemma radius (φ : Phase →+* E) (t) : φ (rootVar t)≠0 := ((root_unit t).map φ).ne_zero

lemma held [CharZero E] {F : E → E} (f : Law F) (b : F ∘ B t (φ ∘ position)=0) :
    F (φ (rootVar t))=0 ∧ F ∘ unit φ t=0 := by
  have e := b.trans (zero_smul E (B t (φ ∘ position))).symm
  have y := lengthRate f (radius φ t) (base2 φ t) e
  exact ⟨y.trans (zero_mul _),Place.still f (radius φ t) y e⟩

lemma vary [CharZero E] {D : E → E} {X U : V E} {c : ℝ →+* E}
    (d : Delta c D) (f : D ∘ U=0) (g : D ∘ X=X) (n : X≠0) (z : E) :
    ∃ K : Link c c, K.vec U U ∧ K.vec X (z • X) := by
  obtain ⟨j,h⟩ := Function.ne_iff.mp n
  have y : X j≠0 := h
  obtain ⟨L,l,e⟩ := freely d ((congrFun g j).trans_ne y) (z * X j)
  have i : D ∘ normed X (X j)=0 :=
    Place.still d.law y (a:=1) ((congrFun g j).trans (one_mul _).symm) (g.trans (one_smul _ _).symm)
  have p : L.vec (normed X (X j)) (normed X (X j)) := fun a => l _ (congrFun i a)
  have q := L.scale e p
  rw [unnorm X y,toLine _ j y] at q
  exact ⟨L,fun a => l _ (congrFun f a),q⟩

end
end Three.Place
