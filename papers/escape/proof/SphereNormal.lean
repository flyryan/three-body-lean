import SphereZero

/-! Transport angular momentum along with a supporting plane under a partial specialization. -/
namespace Three.Sphere
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {E L : Type} [Field E] [Field L] {g : ℝ →+* E} {f : ℝ →+* L}
  {Q U V₁ W A : Idx → E} {q u v w : Idx → L} {a b : E} {m : Data}


def Flat {A : Type} [Field A] (n : V A) (u : Idx → A) :=
  n ⋆₃ Ruler.x u=0 ∧ n ⋆₃ Ruler.y u=0

lemma crossMap {x y : V E} {a b : V L} (k : Link g f) (p : k.vec x a) (q : k.vec y b) :
    k.vec (x ×₃ y) (a ×₃ b) := by
  intro i
  fin_cases i
  · exact k.sub (k.times (p 1) (q 2)) (k.times (p 2) (q 1))
  · exact k.sub (k.times (p 2) (q 0)) (k.times (p 0) (q 2))
  exact k.sub (k.times (p 0) (q 1)) (k.times (p 1) (q 0))

lemma angularMap (m : Data) (k : Link g f) (p : k.vec Q q) (r : k.vec U u) :
    k.vec (spin m g Q U) (spin m f q u) := by
  have z (t : Edge) (a : ℝ) :
      k.vec (g a • (B t Q ×₃ B t U)) (f a • (B t q ×₃ B t u)) :=
    k.scale (k.const a) (crossMap k (k.axis p t false) (k.axis r t false))
  exact k.sum (k.sum (z .x _) (z .y _)) (z .z _)

lemma flatSpin {n : V E} (m : Data) (g : ℝ →+* E) (a : Flat n Q) (b : Flat n U) :
    n ×₃ spin m g Q U=0 := by
  have x (t : Edge) (z : Idx → E) (l : Flat n z) : n ⋆₃ B t z=0 := by
    cases t
    · exact l.1
    · exact l.2
    change n ⋆₃ (Ruler.x z+Ruler.y z)=0
    rw [dot_add,l.1,l.2,zero_add]
  have i (t) : n ×₃ (B t Q ×₃ B t U)=0 := by
    rw [double_cross,x t Q a,x t U b,zero_smul,zero_smul,sub_zero]
  rw [spin,Ruler.rot,cross_sum,cross_sum,cross_scaled,cross_scaled,cross_scaled,
    show n ×₃ (Ruler.x Q ×₃ Ruler.x U)=0 from i .x,
    show n ×₃ (Ruler.y Q ×₃ Ruler.y U)=0 from i .y,
    show n ×₃ ((Ruler.x Q+Ruler.y Q) ×₃ (Ruler.x U+Ruler.y U))=0 from i .z,
    smul_zero,smul_zero,smul_zero,add_zero,add_zero]

end
end Three.Sphere
