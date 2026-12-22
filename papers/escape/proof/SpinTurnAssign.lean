import SpinTurnBearing

/-! Every target unit base and height satisfying the orientation conditions can be reached by a partial specialization. -/
namespace Three.SpinTurn
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic _root_.Three.Dilation _root_.Three.SpinAxis _root_.Three.AxisRoom _root_.Three.Place
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {i : Bool} {g : ℝ →+* E} {φ : Phase →+* E}
  {D F Z : E → E} {c d : E} {x y u v z : V E} {Q U A : Idx → E}
  {o e : V E} {R T W : V ℝ}
  {q : Point} {s : Snapshot}



def Allowed (t : Edge) (i : Bool) (ℓ : V ℝ) (S : Set Snapshot) (q : Point) :=
  Aligned t i ℓ q ∧ (i=false → ∃ s∈S, bearing t q=bearing t s.1.pair)

lemma assign (w : Ruler.At m h ℓ S φ) (n : ∃ r∈S, area r≠0)
    (p : Pattern m t i ℓ S) (b : ℓ≠0) (v : m.Valid r)
    (a : Motion m (φ.comp sc) (φ ∘ position) (φ ∘ velocity)
      (φ ∘ (m.derivative ∘ velocity)) F Z)
    (z : Allowed t i ℓ S r.1.pair) :
    ∃ L : Link (φ.comp sc) (φ.comp sc),
      L.vec (Place.unit φ t) ((φ.comp sc) ∘ bearing t r.1.pair) ∧
      L.vec (Axial.H t (φ ∘ position)) ((φ.comp sc) ∘ Axial.H t r.1.pair) := by
  have m₀ := AxisRoom.radial w n p.1 (fun r j => (p.2 r j).1) a
  obtain ⟨_,D,_,d,_,_,f₁,f₂⟩ := m₀.split
  have i₁ := spin w p b a.flow.law a.q
  have i₂ := read w p
  have c := const _ a.flow ℓ
  have k := mapped_ne (φ.comp sc) b
  cases i
  · obtain ⟨s,j,h⟩ := z.2 rfl
    rw [h,pinned w p b j]
    have t₁ : ℓ ⋆₃ Axial.H t r.1.pair=0 := z.1.2
    obtain ⟨L,l⟩ := moving_height (T:=Axial.H t r.1.pair) a.flow d k c
      (nondegenerate w n t true) f₂ (by rw [←map_dot,t₁,map_zero]) i₂.2 i₁
    exact ⟨L,L.refl _,l⟩
  have i₃ : ℓ ⋆₃ B t r.1.pair=0 := z.1.2
  have i₄ : Axial.H t r.1.pair ×₃ ℓ=0 := z.1.1
  have i₅ : ((φ.comp sc) ∘ ℓ) ⋆₃ B t (φ ∘ position)=0 := i₂.2
  refine moving_base a.flow d k c (by rw [←map_dot,bearing_unit v,map_one])
    (Collinear.normalized _ _) ?_ ?_ (rescale a.flow.law i₁ (inv_ne_zero (Place.radius φ t)))
    (Place.held d.law f₁).2 (nondegenerate w n t true) f₂ i₂.1 ?_
  · rw [←map_dot,bearing,normed,dot_mul,i₃,mul_zero,map_zero]
  · rw [Place.unit,normed,dot_mul,i₅,mul_zero]
  rw [←map_cross,i₄,mapped_zero]

end
end Three.SpinTurn
