import ExitTransferSide

/-! Dilation of lengths acts injectively on all squared-distance laws. -/
namespace Three.ExitTransfer
noncomputable section
open RealPhase
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane ExitEntry ExitSpeed RealPhase.Data
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State} {P : Phase}


open MvPolynomial

def resize (d : ℝ) : MvPolynomial Edge ℝ →+* MvPolynomial Edge ℝ :=
  eval₂Hom C (fun i=>C (d^2)*X i)

theorem resize_read (d : ℝ) (Y : Edge→ℝ) (f : MvPolynomial Edge ℝ) :
    eval Y (resize d f)=eval (fun i=>d^2*Y i) f := by
  induction f using MvPolynomial.induction_on with
  | C x=>rw [resize,eval₂Hom_C,eval_C,eval_C]
  | add f g p q=>rw [map_add,map_add,p,q,map_add]
  | mul_X f i p=>
    rw [map_mul,map_mul,p,map_mul,eval_X]
    simp only [resize,eval₂Hom_X',map_mul,eval_C,eval_X]

theorem recover {d : ℝ} (a : d≠0) (e : resize d f=0) : f=0 := by
  apply MvPolynomial.funext
  intro Z
  have h : (fun i=>d^2*(Z i/d^2))=Z:=by
    funext i;field_simp
  have r:= resize_read d (fun i=>Z i/d^2) f
  rw [e,map_zero,h] at r
  exact r.symm.trans (map_zero _).symm

lemma shapes (d : ℝ) (q : Point) :
    ImpulseSieve.speed (d • q)=fun i=>d^2*ImpulseSieve.speed q i := by
  funext i
  rw [ImpulseSieve.speed,ImpulseSieve.norm2,edge_smul,mul_dot,dot_mul,
    ImpulseSieve.speed,ImpulseSieve.norm2]
  ring

end
end Three.ExitTransfer
