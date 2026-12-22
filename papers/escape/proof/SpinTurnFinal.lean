import SpinTurnAssign

/-! The oriented position determines a specialization of the generic positions and all three physical lengths. -/
namespace Three.SpinTurn
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic _root_.Three.Dilation _root_.Three.SpinAxis _root_.Three.AxisRoom _root_.Three.Place
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {i : Bool} {g : ℝ →+* E} {φ : Phase →+* E}
  {D F Z : E → E} {c d : E} {x y u v z : V E} {Q U A : Idx → E}
  {o e : V E} {R T W : V ℝ}
  {q : Point} {s : Snapshot}



lemma perpendicular (b : ℓ≠0) (j : Aligned t i ℓ q) :
    dist q (Axial.left t)=dist q (Axial.right t) := by
  have h := j.1
  rw [cross_flip,neg_eq_zero] at h
  obtain ⟨c,l⟩ := Symmetry.Gram.Coordinates.proportional h (Umbilic.pos b).ne'
  have y : axis t i q ⋆₃ axis t (!i) q=0 := by rw [l,mul_dot,j.2,mul_zero]
  apply Place.arms
  cases i
  · exact y
  rw [dot_comm]
  exact y

theorem directed (w : Ruler.At m h ℓ S φ) (p : Pattern m t false ℓ S) (b : ℓ≠0)
    (j : r∈S) (k : s∈S) : bearing t r.1.pair=bearing t s.1.pair := by
  have d := (pinned w p b j).symm.trans (pinned w p b k)
  exact funext fun i => (φ.comp sc).injective (congrFun d i)

theorem destination (w : Ruler.At m h ℓ S φ) (n : ∃ r∈S, area r≠0)
    (p : Pattern m t i ℓ S) (b : ℓ≠0) (v : m.Valid r)
    (a : Motion m (φ.comp sc) (φ ∘ position) (φ ∘ velocity)
      (φ ∘ (m.derivative ∘ velocity)) F Z)
    (z : Allowed t i ℓ S r.1.pair) :
    ∃ k : Link (φ.comp sc) (RingHom.id ℝ), k.vec (φ ∘ position) r.1.pair ∧
      ∀ j, k.rel (φ (rootVar j)) (dist r.1.pair j) := by
  obtain ⟨L,i₁,i₂⟩ := assign w n p b v a z
  obtain ⟨s,j⟩ : S.Nonempty := n.imp fun _ j => j.1
  obtain ⟨K,_,_⟩ := Place.admitted w (Place.admitted_at j t)
  have h := Place.equivalent w (L.next K i₁ (K.refl _)) (L.next K i₂ (K.refl _))
  have m₀ := AxisRoom.radial w n p.1 (fun r j => (p.2 r j).1) a
  obtain ⟨M,_,x⟩ := AxisRoom.travel w m₀ n p.1 v (perpendicular b z.1) h
    ⟨1,(one_smul _ _).symm⟩
  exact ⟨M,x.q,x.l⟩

end
end Three.SpinTurn
