import SphereLevel

/-! Reflections in the kinetic form and partial specializations with a nonvanishing denominator. -/
namespace Three.Sphere
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {E L : Type} [Field E] [Field L] {g : ℝ →+* E} {f : ℝ →+* L}
  {Q U V₁ W A : Idx → E} {q u v w : Idx → L} {a b : E} {m : Data}
  {k : Link g f}


def mirror (m : Data) (g : ℝ →+* E) (u w : Idx → E) :=
  u+(-(2*weight m g u w)/weight m g w w) • w

lemma norm (e : weight m g W W≠0) :
    weight m g (mirror m g U W) (mirror m g U W)=weight m g U U := by
  rw [mirror,Oval.expand,div_mul_cancel₀ _ e,add_neg_cancel,mul_zero,add_zero]

lemma reach (n : weight m g (V₁-U) (V₁-U)≠0)
    (p : weight m g V₁ V₁=weight m g U U) : mirror m g U (V₁-U)=V₁ :=
  reaches n p

lemma stay (t : weight m g U W=0) : mirror m g U W=U := by
  rw [mirror,t,mul_zero,neg_zero,zero_div,zero_smul,add_zero]

lemma mapMirror (m : Data) (n : weight m f w w≠0) (h : k.vec U u) (v : k.vec W w) :
    k.vec (mirror m g U W) (mirror m f u w) :=
  k.sum h (k.scale (k.div (k.neg (k.times k.two (k.weightMap m h v)))
    (k.weightMap m v v) n) v)

lemma spin_change (m : Data) (g : ℝ →+* E) (Q U W : Idx → E) (a : E) :
    spin m g Q (U+a • W)=spin m g Q U+a • spin m g Q W := by
  have x : Ruler.x (U+a • W)=Ruler.x U+a • Ruler.x W := rfl
  have y : Ruler.y (U+a • W)=Ruler.y U+a • Ruler.y W := rfl
  rw [spin,Ruler.rot,x,y,add_add_add_comm (Ruler.x U) (a • Ruler.x W) (Ruler.y U),
    ←smul_add]
  simp only [Ruler.rot,cross_sum,smul_add,cross_scaled,smul_smul]
  rw [mul_comm a,mul_comm a,mul_comm a]
  abel

end
end Three.Sphere
