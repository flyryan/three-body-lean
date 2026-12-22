import ExitConeClear

/-! Clear the Cartesian coordinates, the positive lengths and their reciprocals. -/
namespace Three.ExitCone
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane 
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h u : Params → Track} {F G : XY → ℝ} {X Y : XY → Point} {P : Phase}


def raw (X Y : XY → Point) (z : XY) : State := (z.1⁻¹ • X z,Y z)

lemma length (a : AnalyticAt ℝ X 0) (p : Apart (X 0)) (i : Edge) :
    Cleared (fun z=>RealPhase.dist (raw X Y z).1 i) := by
  refine ⟨1,_,TailPair.dist_an a p i,fun z e=>?_⟩
  simp only [raw,dist_smul,abs_of_pos (inv_pos.mpr e),pow_one,←mul_assoc,mul_inv_cancel₀ e.ne',
    one_mul]

lemma inverse (a : AnalyticAt ℝ X 0) (p : Apart (X 0)) (i : Edge) :
    Cleared (fun z=>(RealPhase.dist (raw X Y z).1 i)⁻¹) := by
  have u : AnalyticAt ℝ (fun z:XY=>z.1) 0:=analyticAt_fst
  refine ⟨0,_,u.div (TailPair.dist_an a p i) (p i),fun z e=>?_⟩
  change z.1/RealPhase.dist (X z) i = _
  simp only [raw,dist_smul,abs_of_pos (inv_pos.mpr e),pow_zero,one_mul,mul_inv,inv_inv,
    div_eq_mul_inv]

lemma component (a : AnalyticAt ℝ X 0) (b : AnalyticAt ℝ Y 0) (p : Apart (X 0))
    (i : Symbols) : Cleared (fun z=>TailPair.scalar (raw X Y z) i) := by
  rcases i with i|i|i|i
  · exact first (coord a i)
  · exact ordinary (coord b i)
  · exact length a p _
  · exact inverse a p _

theorem polynomial (a : AnalyticAt ℝ X 0) (b : AnalyticAt ℝ Y 0) (p : Apart (X 0))
    (f : MvPolynomial Symbols ℝ) :
    Cleared (fun z=>MvPolynomial.eval (TailPair.scalar (raw X Y z)) f) := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.eval_C]
    exact ordinary analyticAt_const
  | add f l e g =>
    simp only [map_add]
    exact e.add g
  | mul_X f i e =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact e.mul (component a b p i)

end
end Three.ExitCone
