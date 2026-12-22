import RatioEulerFinal

/-! All three lengths are fixed multiples of the first gap on a single shape. -/
namespace Three.RatioLaunch
noncomputable section
open Three RealPhase RealPhase.Data RealPhase.Data.Restriction Axial RealPhase.Data.Trace RatioVertex RatioTrace Ruler RatioEuler
variable {A : Type} [CommRing A] {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {t : Edge} {S : Set Snapshot} {r : Snapshot} {h : ℝ} {ℓ : V ℝ} {a : ℝ} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {n : V ℝ} {k : ℝ} {z : Snapshot}


def factor (k : ℝ) (e : Edge) : ℝ := match e with
  | .x => 1
  | .y => k
  | .z => 1+k

lemma arm_of {q : Point} (g : y q=k • x q) (e : Edge) :
    B e q=factor k e • x q := by
  cases e
  · change x q= (1:ℝ) • x q
    rw [one_smul]
  · exact g
  · change x q+y q=(1+k) • x q
    rw [g,add_smul,one_smul]

lemma distance {q : Point} (g : y q=k • x q) (e : Edge) :
    RealPhase.dist q e=|factor k e| * RealPhase.dist q .x := by
  have p (i : Edge) : 0≤RealPhase.dist q i:= Real.sqrt_nonneg _
  apply (sq_eq_sq₀ (p e) (mul_nonneg (abs_nonneg _) (p .x))).mp
  rw [mul_pow,sq_abs,Axial.length,Axial.length]
  change B e q ⋆₃ B e q=_*(x q ⋆₃ x q)
  rw [arm_of g,mul_dot,dot_mul,←mul_assoc,sq]

lemma constant (b : m.Valid r) (g : y r.1.pair=k • x r.1.pair)
    (i : y z.1.pair=k • x z.1.pair) (f : shape t a r) :
    shape t a z := by
  unfold shape at f ⊢
  rw [distance g (Axial.left t),distance g (Axial.right t),←mul_assoc] at f
  have p:=mul_right_cancel₀ (Place.positive b .x).ne' f
  rw [distance i (Axial.left t),distance i (Axial.right t),p,mul_assoc]

end
end Three.RatioLaunch
