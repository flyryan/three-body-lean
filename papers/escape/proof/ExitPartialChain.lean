import ExitPartialChart

/-! Differentiate a polynomial under a rule on the four input slots. -/
namespace Three.ExitPartial
noncomputable section
open MvPolynomial ExitPlane ExitLift ExitRank ExitRate 
variable {E : Type} [Field E] {s x y z : E} {D W : E → E} {k : ℝ →+* E}
  {U V Z : Edge → E} {a b c : Edge → ℝ}


theorem chain {φ : Form →+* E} {F : Form→E} (l : Rule φ F)
    (h : ∀ x,F (C x)=0) (e : E) (Y : Edge→E)
    (r : F (X none)=e) (w : ∀ i,F (X (some i))=Y i) (f : Form) :
    F f = e*φ (pderiv none f)+weigh Y (grad φ f) := by
  change F f=first φ e Y f
  have q:=diff φ e Y
  induction f using MvPolynomial.induction_on with
  | C x => simp only [h,first,weigh,grad,pderiv_C,map_zero,mul_zero,add_zero]
  | add p t a b => rw [l.add,q.add,a,b]
  | mul_X p i a =>
    rw [l.mul,q.mul,a,slots]
    cases i
    · rw [r,point]
    rw [w,point]

lemma in_field (k : ℝ →+* E) (s : E) (Z : Edge→E)
    (d : Law D) (q : ∀ x,D (k x)=0) (f : Form) :
    D (value k s Z f)=D s*value k s Z (pderiv none f)+
      weigh (D ∘ Z) (grad (value k s Z) f) := by
  have l : Rule (value k s Z) (fun p=>D (value k s Z p)) := by
    constructor
    · intro p t
      rw [map_add,d.add]
    intro p t
    rw [map_mul,prodD d]
  exact chain l (fun x=>by rw [const,q]) (D s) (D ∘ Z) (by rw [at_time])
    (fun i=>by rw [coord,Function.comp_apply]) f

end
end Three.ExitPartial
