import FullNormalDual

/-! The normalized normal and its tangent space. -/
namespace Three.FullNormal
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A W X Y R H C P N V₁ : Idx → E}
  {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {φ : Phase →+* E}


structure Normal (m : Data) (g : ℝ →+* E) (Q N : Idx → E) : Prop where
  nonzero : Q≠0
  norm : Oval.weight m g N Q=Oval.weight m g Q Q
  tangent : ∀ W, Moves g Q W ↔ Oval.weight m g N W=0

lemma construct (w : Ruler.At m h ℓ S φ) (p : (cartEquations S).IsPrime)
    (d : (positionEquations S).height=1)
    (r : ¬Moves (φ.comp sc) (φ ∘ position) (φ ∘ position)) :
    ∃ N, Normal m (φ.comp sc) (φ ∘ position) N := by
  have := Tilt.pos_prime w.level p
  obtain ⟨f,k⟩ := (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one d).principal
  change positionEquations S=Ideal.span {f} at k
  let g := φ.comp sc
  let Q := φ ∘ position
  obtain ⟨G,e⟩ := represent m g (φ.comp embedQ) f
  have a (W) : Moves g Q W ↔ Oval.weight m g G W=0 := (tangent w k).trans (by rw [e])
  have i : Oval.weight m g G Q≠0 := mt (a Q).mpr r
  have z : Q≠0 := by
    intro h
    apply i
    rw [h,right_zero]
  have y := (Oval.positive m g z).ne'
  let c := Oval.weight m g Q Q/Oval.weight m g G Q
  have b : c≠0 := div_ne_zero y i
  refine ⟨c • G,z,?_,?_⟩
  · change Oval.weight m g (c • G) Q=Oval.weight m g Q Q
    unfold c
    rw [Oval.coeff,div_mul_cancel₀ _ i]
  intro W
  change Moves g Q W ↔ Oval.weight m g (c • G) W=0
  rw [a,Oval.coeff,mul_eq_zero]
  simp only [b,false_or]

variable (n : Normal m g Q N)
include n

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma Normal.orthogonal (l : Moves g Q W) : Oval.weight m g N W=0 :=
  (n.tangent _).mp l

lemma Normal.size : 0<Oval.weight m g Q Q := Oval.positive m g n.nonzero

lemma Normal.rigid : ¬Moves g Q Q :=
  fun y => n.size.ne' (n.norm.symm.trans (n.orthogonal y))

lemma Normal.narrow : narrow m g Q :=
  fun y => n.rigid (y Q (radial_spin m g Q))

lemma Normal.reduce (W : Idx → E) : ∃ a : E, Moves g Q (W-a • Q) := by
  refine ⟨Oval.weight m g N W/Oval.weight m g Q Q,(n.tangent _).mpr ?_⟩
  rw [right_sub,right_coeff,n.norm,div_mul_cancel₀ _ n.size.ne',sub_self]

lemma Normal.detect (v : Oval.weight m g W Q=0)
    (y : ∀ V, Moves g Q V → Oval.weight m g W V=0) : W=0 := by
  obtain ⟨a,d⟩ := n.reduce W
  have b := y _ d
  rw [right_sub,right_coeff,v,mul_zero,sub_zero] at b
  by_contra t
  exact (Oval.positive m g t).ne' b

end
end Three.FullNormal
