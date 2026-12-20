import SphereConservation

/-! Replace the velocity coordinates while keeping the entire coefficient ring, including all distances. -/
namespace Three.Sphere
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {E L : Type} [Field E] [Field L] {g : ℝ →+* E} {f : ℝ →+* L}
  {Q U V₁ W A : Idx → E} {q u v w : Idx → L} {a b : E} {m : Data}
  {φ : Phase →+* E} {ψ : Phase →+* L} {k : Link g f}


open MvPolynomial

def insert (φ : Phase →+* E) (u : Idx → E) : Phase →+* E :=
  eval₂Hom (φ.comp C) u

lemma base (φ : Phase →+* E) (u : Idx → E) (t : domain) :
    insert φ u (C t)=φ (C t) := eval₂Hom_C _ _ _

lemma inserted (φ : Phase →+* E) (u : Idx → E) : insert φ u ∘ velocity=u :=
  funext fun _ => eval₂Hom_X' _ _ _

lemma fixed (φ : Phase →+* E) (u : Idx → E) : (insert φ u).comp sc=φ.comp sc :=
  RingHom.ext fun r => base φ u (RealPhase.line r)

lemma pos (φ : Phase →+* E) (u : Idx → E) : insert φ u ∘ position=φ ∘ position :=
  funext fun i => base φ u (RealPhase.Q i)

lemma read (x : k.vec U u)
    (a : ∀ t : domain, k.rel (φ (C t)) (ψ (C t))) (p : Phase) :
    k.rel (insert φ U p) (insert ψ u p) := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [base,base];exact a r
  | add p r h j => rw [map_add,map_add];exact k.plus h j
  | mul_X p i h =>
    rw [map_mul,map_mul]
    exact k.times h (by
      change k.rel ((insert φ U ∘ velocity) i) ((insert ψ u ∘ velocity) i)
      rw [inserted,inserted];exact x i)

lemma initial (φ : Phase →+* E) : insert φ (φ ∘ velocity)=φ := by
  apply RingHom.ext
  intro p
  induction p using MvPolynomial.induction_on with
  | C r => exact base _ _ _
  | add p r h j => rw [map_add,map_add,h,j]
  | mul_X p i h =>
    rw [map_mul,map_mul,h,insert,eval₂Hom_X']
    rfl

end
end Three.Sphere
