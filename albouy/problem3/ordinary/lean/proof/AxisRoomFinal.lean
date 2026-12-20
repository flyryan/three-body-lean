import AxisRoomCoast

/-! Transport all three positive lengths along any permitted pair of directions. -/
namespace Three.AxisRoom
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic _root_.Three.Dilation _root_.Three.SpinAxis
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {i : Bool} {g : ℝ →+* E} {φ : Phase →+* E}
  {D F Z : E → E} {c d : E} {x y u v z : V E} {Q U A : Idx → E}
  {T : V ℝ}
open _root_.Three.Place


lemma travel (w : Ruler.At m h ℓ S φ) (a : Stretch.Moves (φ.comp sc) t (φ ∘ position))
    (n : ∃ r∈S, area r≠0) (l : Match m t S) (s : m.Valid r)
    (e : dist r.1.pair (Axial.left t)=dist r.1.pair (Axial.right t))
    (o : admits t S (bearing t r.1.pair) T)
    (v : ∃ x : ℝ, Axial.H t r.1.pair=x • T) :
    ∃ (K : Link (φ.comp sc) (RingHom.id ℝ)) (P : V E), Arrival φ t r K P T := by
  obtain ⟨K,b,i⟩ := admitted w o
  obtain ⟨_,_,d,f,d₁,d₂,f₁,f₂⟩ := a.split
  obtain ⟨L,x,y,z⟩ := Place.orient d (Place.base2 φ t) (Place.radius φ t) d₁ d₂ b i (dist r.1.pair t)
  obtain ⟨c,eq⟩ := v
  have j := Place.held f.law f₁
  have g := Place.model w l (n.imp fun _ h => h.1)
  have g' := Place.actual s e
  obtain ⟨M,P,base,bearing',alt,A,B',C,D⟩ := align g f j.1 f₂ j.2 (nondegenerate w n t true) x y z
    ((dist r.1.pair t+2*dist r.1.pair (Axial.left t))⁻¹*c)
  rw [←smul_smul,←eq] at alt
  change M.vec _ (normed (Axial.H t r.1.pair)
    (dist r.1.pair t+2*dist r.1.pair (Axial.left t))) at alt
  have h := g.newArm g' base alt
  refine ⟨M,P,M.columns t ?_ ?_,lengths w l base h e,bearing',A,B',C,D⟩
  · have y' := M.scale base bearing'
    rwa [Place.unit,bearing,unnorm _ g.base,unnorm _ g'.base] at y'
  have y' := M.scale (M.plus base h) alt
  rwa [unnorm _ g.sum,unnorm _ g'.sum] at y'

end
end Three.AxisRoom
