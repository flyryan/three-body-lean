import ExitPartialChain

/-! An infinite set of real parameters suffices for directional derivatives in the ambient field. -/
namespace Three.ExitPartial
noncomputable section
open MvPolynomial ExitPlane ExitLift ExitRank ExitRate 
variable {E : Type} [Field E] {s x y z : E} {D W : E → E} {k : ℝ →+* E}
  {U V Z : Edge → E} {a b c : Edge → ℝ}


def line (k : ℝ →+* E) (s : E) (Z U : Edge→E) : Form →+* Polynomial E :=
  value (Polynomial.C.comp k) (Polynomial.C s)
    (fun j=>Polynomial.C (Z j)+Polynomial.X * Polynomial.C (U j))

def slide (Z U : Edge→E) (x : E) (j : Edge) := Z j+x*U j

lemma trace (k : ℝ →+* E) (s : E) (Z U : Edge→E) (x : E) (f : Form) :
    Polynomial.eval x (line k s Z U f)=value k s (slide Z U x) f := by
  have a : (Polynomial.evalRingHom x).comp (line k s Z U) =
      value k s (slide Z U x) := by
    apply MvPolynomial.ringHom_ext
    · intro y
      rw [RingHom.comp_apply,line,const,RingHom.comp_apply,Polynomial.coe_evalRingHom,
        Polynomial.eval_C,const]
    intro i
    rw [RingHom.comp_apply,line,Polynomial.coe_evalRingHom]
    cases i
    · rw [at_time,at_time,Polynomial.eval_C]
    rw [coord,coord,slide]
    simp only [Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X]
  exact DFunLike.congr_fun a f

def push (k : ℝ →+* E) (s : E) (Z U : Edge→E) (f : Form) :=
  Polynomial.eval 0 (Polynomial.derivative (line k s Z U f))

lemma zero_line (k : ℝ →+* E) (s : E) (Z U : Edge→E) (f : Form) :
    Polynomial.eval 0 (line k s Z U f)=value k s Z f := by
  rw [trace]
  rw [show slide Z U 0=Z by funext j;rw [slide,zero_mul,add_zero]]

lemma rule (k : ℝ →+* E) (s : E) (Z U : Edge→E) : Rule (value k s Z) (push k s Z U) := by
  constructor
  · intro p q
    rw [push,map_add,Polynomial.derivative_add,Polynomial.eval_add]
    rfl
  intro p q
  simp only [push,map_mul,Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,zero_line]

end
end Three.ExitPartial
