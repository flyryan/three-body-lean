import SpinTurnRead

/-! The base on the angular momentum line has one common directed unit vector. -/
namespace Three.SpinTurn
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic _root_.Three.Dilation _root_.Three.SpinAxis _root_.Three.AxisRoom _root_.Three.Place
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {i : Bool} {g : ℝ →+* E} {φ : Phase →+* E}
  {D F Z : E → E} {c d : E} {x y u v z : V E} {Q U A : Idx → E}
  {o e : V E} {R T W : V ℝ}


omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma bearing_unit (a : m.Valid r) (t : Edge) :
    bearing t r.1.pair ⋆₃ bearing t r.1.pair=1 := by
  rw [←Place.shot a]
  exact Collinear.normalized _ _

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma same_image {k : Link g (RingHom.id ℝ)} (p : k.vec x T) (q : k.vec x W) : T=W :=
  sub_eq_zero.mp (funext fun j => k.vanish (k.sub (p j) (q j)) (sub_self _))

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma unit_constant {k : Link g (RingHom.id ℝ)} (p : k.vec x T)
    (a : T ⋆₃ T=1) (b : x ⋆₃ x=1) (q : x ×₃ (g ∘ T)=0) : x=g ∘ T := by
  obtain ⟨σ,_,s⟩ := Collinear.bySign (U:=g ∘ T) (by rw [←map_dot,a,map_one]) b
    (by rw [cross_flip,q,neg_zero]) g
  rw [s] at p
  have j : k.vec (g σ • (g ∘ T)) (σ • T) := k.scale (k.const σ) (k.refl _)
  have h := same_image p j
  rw [s]
  exact (show g σ • (g ∘ T)=g ∘ (σ • T) from
    funext fun _ => (map_mul g _ _).symm).trans (congrArg (fun v => g ∘ v) h.symm)

lemma pinned (w : Ruler.At m h ℓ S φ) (p : Pattern m t false ℓ S) (b : ℓ≠0)
    (j : r∈S) : Place.unit φ t=(φ.comp sc) ∘ bearing t r.1.pair := by
  obtain ⟨K,d,_⟩ := Place.admitted w (Place.admitted_at j t)
  apply unit_constant d (bearing_unit (w.valid r j) t) (Collinear.normalized _ _)
  apply common (mapped_ne (φ.comp sc) b)
  · rw [Place.unit,normed,scaled_cross]
    have y : B t (φ ∘ position) ×₃ ((φ.comp sc) ∘ ℓ)=0 := (read w p).1
    rw [y,smul_zero]
  rw [←map_cross,bearing,normed,scaled_cross]
  have v : B t r.1.pair ×₃ ℓ=0 := (p.2 _ j).2.1.1
  rw [v,smul_zero,mapped_zero]

end
end Three.SpinTurn
