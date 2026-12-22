import ExitEventuallyFinal

/-! Separate the two parities at a single side. -/
namespace Three.ExitLength
noncomputable section
open RealPhase
open MvPolynomial
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane RealPhase.Data ExitScalene ExitEventually
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State} {p u : ℝ → Triple}


def squareAt (i : Edge) (x : Edge→ℝ) (j : Edge) := if j=i then x j ^2 else x j
def reflectAt (i : Edge) (x : Edge→ℝ) (j : Edge) := if j=i then -x j else x j

lemma parts (i : Edge) (f : MvPolynomial Edge ℝ) :
    ∃ e o : MvPolynomial Edge ℝ, ∀ x : Edge → ℝ,
      eval x f = eval (squareAt i x) e+x i * eval (squareAt i x) o := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    exact ⟨C r,0,fun x=>by simp⟩
  | add f g a b =>
    obtain ⟨e,o,l⟩:=a
    obtain ⟨d,p,k⟩:=b
    refine ⟨e+d,o+p,fun x=>?_⟩
    rw [map_add,l,k,map_add,map_add]
    ring
  | mul_X f j a =>
    obtain ⟨e,o,l⟩:=a
    by_cases h : j=i
    · subst j
      refine ⟨X i*o,e,fun x=>?_⟩
      rw [map_mul,l,eval_X,map_mul,eval_X,show squareAt i x i=x i^2 by simp [squareAt]]
      ring
    · refine ⟨e*X j,o*X j,fun x=>?_⟩
      rw [map_mul,l,eval_X,map_mul,map_mul,eval_X,
        show squareAt i x j=x j by simp [squareAt,h]]
      ring

def changeSign (i : Edge) : MvPolynomial Edge ℝ →+* MvPolynomial Edge ℝ :=
  eval₂Hom C fun j=> if j=i then -X j else X j

lemma reflected (i : Edge) (x : Edge→ℝ) (f : MvPolynomial Edge ℝ) :
    eval x (changeSign i f)=eval (reflectAt i x) f := by
  induction f using MvPolynomial.induction_on with
  | C r=>rw [changeSign,eval₂Hom_C,eval_C,eval_C]
  | add f g p q=>rw [map_add,map_add,p,q,map_add]
  | mul_X f j p=>
    rw [map_mul,map_mul,p,map_mul,eval_X]
    by_cases h : j=i <;> simp [changeSign,reflectAt,h]

lemma never_zero (i : Edge) (a : f≠0) : changeSign i f≠0 := by
  intro b
  apply a
  apply MvPolynomial.funext
  intro x
  have w : reflectAt i (reflectAt i x)=x := by
    funext j
    by_cases h : j=i <;> simp [reflectAt,h]
  have k:=reflected i (reflectAt i x) f
  rw [w,b,map_zero] at k
  exact k.symm.trans (map_zero _).symm

end
end Three.ExitLength
