import SpinTurnFinal

/-! An affine velocity plane with two free coordinates and a fixed drift, orthogonal for the kinetic energy. -/
namespace Three.Offset
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic _root_.Three.Dilation _root_.Three.Oval _root_.Three.Place MvPolynomial
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {i : Bool} {g : ℝ →+* E} {φ : Phase →+* E}
  {Z : E → E} {x y : E} {u v c U Q : Idx → E}
  {a b e P W : Point} {z l : ℝ} {K : Link g (RingHom.id ℝ)}


structure Form (m : Data) (g : ℝ →+* E) (Z : E → E) (u v c : Idx → E) : Prop where
  left : u≠0
  right : v≠0
  fu : Z ∘ u=0
  fv : Z ∘ v=0
  fc : Z ∘ c=0
  uv : weight m g u v=0
  uc : weight m g u c=0
  vc : weight m g v c=0

variable (j : Form m g Z u v c)
include j

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma Form.perp (y : E) : weight m g u (y • v+c)=0 := by
  rw [Oval.sym,Oval.lin,Oval.coeff,Oval.sym m g v,Oval.sym m g c,j.uv,j.uc,mul_zero,add_zero]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma Form.split (x y : E) :
    weight m g (x • u+(y • v+c)) (x • u+(y • v+c)) =
      weight m g u u*(x*x)+weight m g v v*(y*y)+weight m g c c := by
  rw [splitWeight (j.perp _),splitWeight j.vc,add_assoc]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma Form.rates (d : Law Z) (w : U=x • u+(y • v+c)) (s : Z ∘ U≠0) :
    Z x≠0 ∨ Z y≠0 := by
  by_contra! h
  apply s
  rw [w,addV d,addV d,coeffV d,coeffV d,j.fu,j.fv,j.fc,h.1,h.2,smul_zero,smul_zero,
    zero_smul,zero_smul,add_zero,add_zero,add_zero]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma Form.ellipse (d : Delta g Z) (w : U=x • u+(y • v+c)) (s : Z ∘ U≠0)
    (k : Z (weight m g U U)=0) :
    Ellipse Z (weight m g u u) (weight m g v v) (weight m g U U-weight m g c c) x y (-x) y := by
  refine ⟨Oval.fixed d.law d.fixed j.fu j.fu,Oval.fixed d.law d.fixed j.fv j.fv,
    by rw [d.law.sub,k,Oval.fixed d.law d.fixed j.fc j.fc,sub_zero],j.rates d.law w s,?_,?_⟩
  · rw [w,j.split,add_sub_cancel_right]
  rw [neg_mul_neg,w,j.split,add_sub_cancel_right]

end
end Three.Offset
