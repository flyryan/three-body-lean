import CircleFinal

/-! All homogeneous consequences of the ordinary position equations. -/
namespace Three.Projective
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {F Z D : E → E}
open RealPhase.Fibre
open MvPolynomial


def cone (S : Set Snapshot) : Ideal R where
  carrier := {f | ∀ r∈S, ∀ t : ℝ, eval (t • r.1.pair) f=0}
  zero_mem' := fun _ _ _ => map_zero _
  add_mem' := fun {x y} h k r a t => by rw [map_add,h r a t,k r a t,zero_add]
  smul_mem' := fun x y h r a t => by
    change eval (t • r.1.pair) (x*y)=0
    rw [map_mul,h _ a t,mul_zero]

lemma ordinary {p : R} (k : p∈cone S) (j : r∈S) : eval r.1.pair p=0 := by
  simpa only [one_smul] using k r j 1

lemma radial {p : R} (k : p∈cone S) : derivVec X p∈cone S := by
  intro r j a
  have z := Stretch.directional (a • r.1.pair) (a • r.1.pair) p
  have i : (fun t : ℝ => eval (a • r.1.pair+t • a • r.1.pair) p)=fun _ => 0 := by
    funext t
    rw [smul_smul,←add_smul,k r j]
  rw [i] at z
  have t := z.unique (hasDerivAt_const _ _)
  simp only [derivVec,map_sum,map_mul,eval_X,Function.comp_apply,eval_C] at t ⊢
  exact t

def sample (φ : Phase →+* E) (t : ℝ) : R →+* E :=
  eval₂Hom (φ.comp sc) (φ (sc t) • (φ ∘ position))

def expand (t : ℝ) : R →+* R := eval₂Hom C ((C t : R) • X)

lemma read (t : ℝ) :
    (eval r.1.pair).comp (expand t)=eval (t • r.1.pair) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,expand,eval₂Hom_C,eval_C,eval_C]
  intro i
  rw [RingHom.comp_apply,expand,eval₂Hom_X',eval_X,Pi.smul_apply,smul_eq_mul,
    map_mul,eval_C,eval_X]
  rfl

end
end Three.Projective
