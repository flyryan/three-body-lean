import DilationShears

/-! A condition on polynomial relations under uniform rescaling. The scaled configuration need not be physically accessible at the prescribed energy. -/
namespace Three.Dilation
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {F Z D : E → E}
open RealPhase.Fibre
open MvPolynomial
variable {a b c d : ℝ}


def conical (S : Set Snapshot) : Prop :=
  ∀ p∈positionEquations S, ∀ r∈S, ∀ t : ℝ, eval (t • r.1.pair) p=0

def limited (S : Set Snapshot) : Prop :=
  ∃ p∈positionEquations S, ∃ r∈S, ∃ a b c d : ℝ, eval (mix r.1.pair a b c d) p≠0

lemma change_forbidden (q : limited S) : ¬Restriction.All (positionEquations S) := by
  rintro l
  obtain ⟨p,u,r,v,a,b,c,d,i⟩ := q
  apply i
  exact l.closed (x:=r.1.b-r.1.a) (y:=r.1.c-r.1.b) (fun _ t => t r v) a b c d p u

lemma differential (q : conical S) :
    Restriction.Holds (positionEquations S) 1 0 0 1 := by
  refine ⟨derivVec X,deriv_law _,derivVec_C _,?_,?_,?_⟩
  · intro p l r v
    have j := Stretch.directional r.1.pair r.1.pair p
    have i : (fun t : ℝ => eval (r.1.pair+t • r.1.pair) p)=fun _ => 0 := by
      funext t
      simpa only [add_smul,one_smul] using q p l r v (1+t)
    rw [i] at j
    have t := j.unique (hasDerivAt_const _ _)
    simp only [derivVec,map_sum,map_mul,eval_X,Function.comp_apply,eval_C] at t ⊢
    exact t
  · intro i
    rw [Xd,left,derivVec_X,map_one,map_zero,one_mul,zero_mul,add_zero]
  intro i
  rw [Yd,right,derivVec_X,map_one,map_zero,one_mul,zero_mul,zero_add]

lemma restricted [CharZero E] (w : Ruler.At m h ℓ S φ) (l : limited S) :
    narrow m (φ.comp sc) (φ ∘ position) :=
  fun a => change_forbidden l (total w a)

end
end Three.Dilation
