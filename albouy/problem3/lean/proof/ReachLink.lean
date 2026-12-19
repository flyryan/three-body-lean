import ReachPosition

/-! A position satisfying the lifted equations admits a specialization of the generic position and all lengths. -/
namespace Three.Reach
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {E : Type} [Field E] {φ : Phase →+* E} {Z D F : E → E}
  {g : ℝ →+* E} {Q U V₁ W A : Idx → E} {a b : E}
  {κ : Link (φ.comp sc) (RingHom.id ℝ)} {u : Triple} {e : V ℝ} {N : V E}
  {O T : Idx → E} {o w : Point} {z : ℝ}


structure PointAt (φ : Phase →+* E) (x : Point) (k : Link (φ.comp sc) (RingHom.id ℝ)) : Prop where
  coords : k.vec (φ ∘ position) x
  lengths : ∀ j, k.rel (φ (rootVar j)) (dist x j)

lemma landing (d : Ruler.At m h ℓ S φ) (k : above S r) (v : m.Valid r) :
    ∃ l : Link (φ.comp sc) (RingHom.id ℝ), PointAt φ r.1.pair l := by
  let ψ := observe (relative r)
  have a (t) : Share (φ.comp baseMap) (ψ.comp baseMap) ((φ.comp sc) t) ((RingHom.id ℝ) t) := by
    have u : Share (φ.comp baseMap) (ψ.comp baseMap) (φ (sc t)) (observe (relative r) (sc t)) :=
      Share.common _ _ (RealPhase.line t)
    rw [read_scalar v] at u
    exact u
  let L := Link.ofShare (share d k) a
  refine ⟨L,?_,?_⟩
  · rw [←read_q v]
    exact Together.same (φ.comp baseMap) (ψ.comp baseMap) RealPhase.Q
  intro j
  rw [←Jacobi.root_value v]
  exact Share.common (φ.comp baseMap) (ψ.comp baseMap) (ρ j)

lemma PointAt.bearing (a : PointAt φ x κ) (v : m.Valid r) (e : x=r.1.pair) (j) :
    κ.vec (Place.unit φ j) (Place.bearing j x) := by
  subst x
  exact κ.normed (κ.axis a.coords j false) (a.lengths j) (r.1.admissible.mpr v.1 j)

end
end Three.Reach
