import SpherePlanar

/-! The velocity comparison within a fixed plane works at every point, even a straight configuration. -/
namespace Three.Sphere
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {E : Type} [Field E] {φ : Phase →+* E} {Z D F : E → E}
  {g : ℝ →+* E} {Q U V₁ W A : Idx → E} {a b : E}
  {N : V E} {e : V ℝ} {u : Triple} {κ : Link g (RingHom.id ℝ)}


open Three.Frame Three.RealPhase.Data.Frame

lemma genericPlane (d : Ruler.At m h ℓ S φ) (a : ∀ r∈S, Flat e r.1.pair) :
    Flat ((φ.comp sc) ∘ e) (φ ∘ position) := by
  obtain ⟨i,j⟩ := Sphere.equations d.level a
  have l := (d.vanishes _).mpr i
  have z := (d.vanishes _).mpr j
  rw [Frame.dot,map_dot] at l z
  exact ⟨l,z⟩

theorem ground (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (a : ∃ r∈S, area r≠0)
    (k : (cartEquations S).height=(positionEquations S).height+4)
    (n : e≠0) (f : ∀ r∈S, Frame.inPlane e r)
    (l : (q,u)∈S) (b : (q,v)∈m.shell h ℓ) (t : Frame.inPlane e (q,v)) : (q,v)∈S := by
  obtain ⟨U,i,_⟩ := Jacobi.generic (W:=relative '' S) ((same_prime s).mp p)
  have d : Ruler.At m h ℓ S (germAt U) := ⟨s,i⟩
  obtain ⟨κ,hq,hv⟩ := pointLink d l
  let g := (germAt U).comp sc
  have z : (g ∘ e) ⋆₃ (g ∘ e)≠0 := by
    rw [←map_dot]
    exact (map_ne_zero _).mpr (norm_positive n).ne'
  have j := genericPlane d (e:=e) (fun r w => (Sphere.inPlane.mp (f r w)).1)
  obtain ⟨y,w⟩ := Sphere.inPlane.mp t
  have r := nonzeroRotor m n y (Ruler.x_ne b.1)
  have m₀ := w.diff (Sphere.inPlane.mp (f _ l)).2
  have z₀ : spin m (RingHom.id ℝ) q.pair (v.pair-u.pair)=0 := by
    rw [spinSub,sub_eq_zero]
    exact (levelSpin b).trans (levelSpin (s l)).symm
  obtain ⟨_,h₀,e₀⟩ := adjust z j ((planar e q.pair).constants g) (m₀.constants g) hq
    (κ.refl _) (κ.refl _) r z₀
  exact newPoint d c (Sphere.active s p k) (tight d a k) b.1 b.2.1 hq hv e₀ h₀ (sameK (s l) b)

end
end Three.Sphere
