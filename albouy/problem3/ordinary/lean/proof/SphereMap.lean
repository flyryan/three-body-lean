import SphereTarget

/-! Angular momentum of a linear combination of the two position differences. -/
namespace Three.Sphere
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {E L : Type} [Field E] [Field L] {g : ℝ →+* E} {f : ℝ →+* L}
  {Q U V₁ W A : Idx → E} {q u v w : Idx → L} {a b : E} {m : Data}


def mix {A : Type} [Field A] (Q : Idx → A) (a b c d : A) :=
  pack (a • Ruler.x Q+b • Ruler.y Q) (c • Ruler.x Q+d • Ruler.y Q)

def skew {A : Type} [Field A] (m : Data) (g : ℝ →+* A) (a b c d : A) :=
  g (m.m₁*m.m₂)*b-g (m.m₂*m.m₃)*c+g (m.m₁*m.m₃)*(b+d-a-c)

lemma momentum (m : Data) (g : ℝ →+* E) (Q : Idx → E) (a b c d : E) :
    spin m g Q (mix Q a b c d)=skew m g a b c d • (Ruler.x Q ×₃ Ruler.y Q) := by
  let x := Ruler.x Q
  let y := Ruler.y Q
  have h : Ruler.x (mix Q a b c d)=a • x+b • y := rfl
  have l : Ruler.y (mix Q a b c d)=c • x+d • y := rfl
  rw [spin,Ruler.rot,h,l]
  change _ • (x ×₃ _)+_ • (y ×₃ _)+_ • ((x+y) ×₃ _)=_ • (x ×₃ y)
  simp only [sum_cross,cross_sum,cross_scaled,cross_self,cross_flip y x]
  funext i
  simp only [skew,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,Pi.zero_apply,smul_eq_mul]
  ring

lemma mapMix (k : Link g f) (i : k.vec Q q) (a b c d : ℝ) :
    k.vec (mix Q (g a) (g b) (g c) (g d)) (mix q (f a) (f b) (f c) (f d)) := by
  have x : k.vec (Ruler.x Q) (Ruler.x q) := fun j => i (.inl j)
  have y : k.vec (Ruler.y Q) (Ruler.y q) := fun j => i (.inr j)
  rintro (j|j)
  · exact k.sum (k.scale (k.const a) x) (k.scale (k.const b) y) j
  exact k.sum (k.scale (k.const c) x) (k.scale (k.const d) y) j

end
end Three.Sphere
