import ReachCenterMap

/-! At nonzero angular momentum the same plane and lifted position equations suffice. -/
namespace Three.Reach
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {E : Type} [Field E] {φ : Phase →+* E} {Z D F : E → E}
  {g : ℝ →+* E} {Q U V₁ W A : Idx → E} {a b : E}
  {κ : Link (φ.comp sc) (RingHom.id ℝ)} {u : Triple} {e : V ℝ} {N : V E}
  {O T : Idx → E} {o w : Point} {z : ℝ}


theorem ground (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (a : ∃ r∈S, area r≠0)
    (k : (cartEquations S).height=(positionEquations S).height+4)
    (n : ℓ≠0) (f : ∀ r∈S, Frame.inPlane ℓ r)
    (v : r∈m.shell h ℓ) (l : above S r) (t : Frame.inPlane ℓ r) : r∈S := by
  obtain ⟨U,i,_⟩ := Jacobi.generic (W:=relative '' S) ((same_prime s).mp p)
  have d : Ruler.At m h ℓ S (germAt U) := ⟨s,i⟩
  obtain ⟨L,j⟩ := landing d l v.1
  let g := (germAt U).comp sc
  have z : (g ∘ ℓ) ⋆₃ (g ∘ ℓ)≠0 := by
    rw [←map_dot]
    exact (map_ne_zero _).mpr (norm_positive n).ne'
  have b := genericPlane d (e:=ℓ) (fun r i => (Sphere.inPlane.mp (f r i)).1)
  obtain ⟨u,w⟩ := Sphere.inPlane.mp t
  have nr := nonzeroRotor m n u (Ruler.x_ne v.1)
  have y : r.1.pair≠0 := fun h => Ruler.x_ne v.1 (by rw [h];rfl)
  have r₀ := (Oval.positive m (RingHom.id ℝ) y).ne'
  have co := center b (L.nz (L.weightMap m j.coords j.coords) r₀) (value d)
  have ct := center u r₀ (levelSpin v)
  have m₀ := w.diff (supported m (RingHom.id ℝ) ℓ r.1.pair)
  have z₀ : spin m (RingHom.id ℝ) r.1.pair
      (r.2.pair-pivot m (RingHom.id ℝ) ℓ r.1.pair)=0 := by
    rw [spinSub,ct.equal,sub_self]
  obtain ⟨_,h₀,e₀⟩ := adjust z b ((planar ℓ r.1.pair).constants g) (m₀.constants g)
    j.coords (L.refl _) (L.refl _) nr z₀
  exact arrive d (active s p k) (tight d a k) c (Jacobi.germ_roots U)
    v j co (pivotMap j.coords v.1) e₀ h₀

end
end Three.Reach
