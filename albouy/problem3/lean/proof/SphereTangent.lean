import SphereMirror

/-! There is a nonzero change of velocities orthogonal to the velocity and in the angular kernel. -/
namespace Three.Sphere
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {E : Type} [Field E] {φ : Phase →+* E} {Z D F : E → E}
  {g : ℝ →+* E} {Q U V₁ W A : Idx → E} {a b : E}


lemma zeroSpin (m : Data) (g : ℝ →+* E) (Q : Idx → E) : spin m g Q 0=0 := by
  simp only [spin,Ruler.rot,show Ruler.x (0 : Idx → E)=0 from rfl,
    show Ruler.y (0 : Idx → E)=0 from rfl,cross_zero,add_zero,smul_zero]

lemma spinSub (m : Data) (g : ℝ →+* E) (Q U W : Idx → E) :
    spin m g Q (U-W)=spin m g Q U-spin m g Q W := by
  simpa only [neg_one_smul,sub_eq_add_neg] using spin_change m g Q U W (-1)

lemma spinSum (m : Data) (g : ℝ →+* E) (Q U W : Idx → E) :
    spin m g Q (U+W)=spin m g Q U+spin m g Q W := by
  simpa only [one_smul] using spin_change m g Q U W 1

lemma orthogonal [CharZero E] (d : Delta g Z) (h : Z (weight m g U U)=0) :
    weight m g U (Z ∘ U)=0 := by
  apply mul_left_cancel₀ (two_ne_zero (α:=E))
  rw [mul_zero,←h]
  simp only [Oval.weight,d.law.add,prodD d.law,d.fixed,zero_mul,zero_add,dif_sq d.law,diffB d.law]
  ring

lemma perpendicular [CharZero E] (w : Ruler.At m h ℓ S φ) (n : ¬algebraicRates S) :
    ∃ W : Idx → E, W≠0 ∧ weight m (φ.comp sc) (φ ∘ velocity) W=0 ∧
      spin m (φ.comp sc) (φ ∘ position) W=0 := by
  obtain ⟨Z,z,l,i⟩ := Jacobi.vertical w.valid w.kernel n
  have d : Delta (φ.comp sc) Z := ⟨z,((Fibre.fixes_iff z).mp l).1⟩
  exact ⟨_,fun j => i (fun b => congrFun j b),orthogonal d (heldWeight w z l),w.constant z l⟩

lemma active (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (k : (cartEquations S).height=(positionEquations S).height+4) : ¬algebraicRates S := by
  intro n
  have e := (rates_iff p).mpr n
  rw [k] at e
  have v := Ideal.height_ne_top (Tilt.pos_prime s p).ne_top
  have g := (ENat.add_le_add_iff_left v).mp e.ge
  norm_num at g

end
end Three.Sphere
