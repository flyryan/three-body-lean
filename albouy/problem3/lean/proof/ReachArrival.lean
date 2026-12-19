import ReachMember

/-! A nonzero radial direction handles the case where the desired velocity is the center. -/
namespace Three.Reach
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {E : Type} [Field E] {φ : Phase →+* E} {Z D F : E → E}
  {g : ℝ →+* E} {Q U V₁ W A : Idx → E} {a b : E}
  {κ : Link (φ.comp sc) (RingHom.id ℝ)} {u : Triple} {e : V ℝ} {N : V E}
  {O T : Idx → E} {o w : Point} {z : ℝ}


lemma spinSelf (m : Data) (g : ℝ →+* E) (Q : Idx → E) : spin m g Q Q=0 := by
  rw [Sphere.spin,Ruler.rot,cross_self,cross_self,cross_self,smul_zero,smul_zero,smul_zero,add_zero,add_zero]

lemma arrive [LinearOrder E] [IsStrictOrderedRing E] (d : Ruler.At m h ℓ S φ)
    (n : ¬algebraicRates S) (x : Tight φ) (c : m.algebraicOnEnergy h S)
    (s : Roots E) (v : r∈m.shell h ℓ) (k : PointAt φ r.1.pair κ)
    (j : Center m (φ.comp sc) (φ ∘ position) (φ ∘ velocity) O)
    (i : κ.vec O o) (u : κ.vec W (r.2.pair-o))
    (l : spin m (φ.comp sc) (φ ∘ position) W=0) : r∈S := by
  by_cases e : r.2.pair=o
  · have y : r.1.pair≠0 := fun h => Ruler.x_ne v.1 (by rw [h];rfl)
    exact member d n x c s v k j i k.coords (spinSelf _ _ _) y
      (z:=0) (by rw [zero_smul,zero_add,e])
  exact member d n x c s v k j i u l (sub_ne_zero.mpr e)
    (z:=1) (by rw [one_smul,sub_add_cancel])

lemma stationary (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S)
    (a : ∃ r∈S, area r≠0)
    (k : (cartEquations S).height=(positionEquations S).height+4)
    (v : r∈m.shell h 0) (b : above S r)
    (g : Fits m r.1.pair r.2.pair) : r∈S := by
  obtain ⟨U,i,_⟩ := Jacobi.generic (W:=relative '' S) ((same_prime s).mp p)
  have d : Ruler.At m h 0 S (germAt U) := ⟨s,i⟩
  obtain ⟨L,j⟩ := landing d b v.1
  obtain ⟨W,y,w⟩ := g.lift j.coords
  have z : spin m ((germAt U).comp sc) (germAt U ∘ position) (germAt U ∘ velocity)=0 := by
    have f := d.value
    rw [smul_zero] at f
    exact f.trans (funext fun _ => ((germAt U).comp sc).map_zero)
  apply arrive d (active s p k) (tight d a k) c (Jacobi.germ_roots U) v j (Center.zero z) L.nil _ y
  rwa [sub_zero]

end
end Three.Reach
