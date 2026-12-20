import ReachMove

/-! Spin constraints give an affine center. The remaining radius is obtained in the ordered generic field. -/
namespace Three.Reach
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {E : Type} [Field E] {φ : Phase →+* E} {Z D F : E → E}
  {g : ℝ →+* E} {Q U V₁ W A : Idx → E} {a b : E}
  {κ : Link (φ.comp sc) (RingHom.id ℝ)} {u : Triple} {e : V ℝ} {N : V E}
  {O T : Idx → E} {o w : Point} {z : ℝ}


structure Center (m : Data) (g : ℝ →+* E) (Q U O : Idx → E) : Prop where
  equal : spin m g Q O=spin m g Q U
  normal : ∀ W, spin m g Q W=0 → weight m g W O=0

lemma Center.zero (i : spin m g Q U=0) : Center m g Q U 0 := by
  refine ⟨(zeroSpin m g Q).trans i.symm,fun W _ => ?_⟩
  rw [Oval.sym]
  simpa only [zero_smul,zero_mul] using Oval.coeff m g 0 W W

lemma Center.radius [LinearOrder E] [IsStrictOrderedRing E] (c : Center m g Q U O)
    (s : Roots E) (v : W≠0) (l : spin m g Q W=0) :
    ∃ a : E, weight m g (a • W+O) (a • W+O)=weight m g U U := by
  by_cases f : U=O
  · exact ⟨0,by rw [zero_smul,zero_add,f]⟩
  have h : spin m g Q (U-O)=0 := by rw [spinSub,c.equal,sub_self]
  have y := Oval.positive m g v
  obtain ⟨a,b⟩ := s _ (div_pos (Oval.positive m g (sub_ne_zero.mpr f)) y)
  have i := splitWeight (c.normal (U-O) h) 1
  rw [one_smul,sub_add_cancel,mul_one,mul_one] at i
  exact ⟨a,by rw [splitWeight (c.normal W l),b,mul_div_cancel₀ _ y.ne',←i]⟩

lemma Center.replace (c : Center m (φ.comp sc) (φ ∘ position) (φ ∘ velocity) O)
    (l : spin m (φ.comp sc) (φ ∘ position) W=0)
    (a : E) (p : weight m (φ.comp sc) (a • W+O) (a • W+O)=
      weight m (φ.comp sc) (φ ∘ velocity) (φ ∘ velocity)) : Same m φ (a • W+O) := by
  refine ⟨p,?_⟩
  rw [spinSum,spinScale,l,smul_zero,zero_add,c.equal]

end
end Three.Reach
