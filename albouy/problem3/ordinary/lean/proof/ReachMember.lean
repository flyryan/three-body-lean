import ReachCenter

/-! A real state is obtained by transferring both signs of a generic velocity component. -/
namespace Three.Reach
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {E : Type} [Field E] {φ : Phase →+* E} {Z D F : E → E}
  {g : ℝ →+* E} {Q U V₁ W A : Idx → E} {a b : E}
  {κ : Link (φ.comp sc) (RingHom.id ℝ)} {u : Triple} {e : V ℝ} {N : V E}
  {O T : Idx → E} {o w : Point} {z : ℝ}


open MvPolynomial

theorem member [LinearOrder E] [IsStrictOrderedRing E] (d : Ruler.At m h ℓ S φ)
    (n : ¬algebraicRates S) (x : Tight φ) (c : m.algebraicOnEnergy h S)
    (s : Roots E) (v : r∈m.shell h ℓ) (k : PointAt φ r.1.pair κ)
    (j : Center m (φ.comp sc) (φ ∘ position) (φ ∘ velocity) O)
    (i : κ.vec O o) (u : κ.vec W w) (l : spin m (φ.comp sc) (φ ∘ position) W=0)
    (b : w≠0) (e : r.2.pair=z • w+o) : r∈S := by
  have y : W≠0 := fun l => b (funext fun t => κ.vanish (u t) (congrFun l t))
  obtain ⟨a,p⟩ := j.radius s y l
  have f := Place.energy d v.1 v.2.1 k.lengths
  rw [←p,e] at f
  have sq := Place.square u i (j.normal W l) b f
  have h₀ := j.replace l a p
  have h₁ := j.replace l (-a) (by rw [←p,splitWeight (j.normal W l),
    splitWeight (j.normal W l),neg_mul_neg])
  obtain ⟨_,F,G⟩ := c
  refine (G _ v.1).mpr ⟨v.2.1,fun t => ?_⟩
  have h : F t∈cartEquations S := fun _ a' => ((G _ (d.valid _ a')).mp a').2 _
  rw [cartVars,e]
  exact Reach.transfer k.coords u i sq (move d n x h₀ h) (move d n x h₁ h)

end
end Three.Reach
