import ExitReadRank

/-! The three ordinary radii give valid roots in the field. -/
namespace Three.ExitRead
noncomputable section
open Filter Topology Set ExitLift ExitGerm ExitRank ExitPartial ExitInitial ExitLowest 
variable {Z U V : ℝ → Edge → ℝ} {a b c : Edge → ℝ} {s t : ℝ} {f : MvPolynomial Edge ℝ}
  {m : RealPhase.Data} {v q w : RealPhase.Point} {δ g : ℝ} {D : E → E}


open RealPhase ExitLine ExitPlane

def rays (v q : Point) := image (radius v q)

lemma roots (h : Scalene v) (m : Data) (d : δ≠0) :
    Roots k time (rays v (offset m v δ))
      (center v (offset m v δ)) (liftSq v (offset m v δ)) := by
  refine ⟨fun i=>nz (f:=fun s=>radius v (offset m v δ) s i)
    (Eventually.of_forall fun s=>no_hit h m d s i),?_,positive h m d⟩
  intro i
  simp only [ExitPulse.normSq,sq]
  apply equals (f:=fun s=>radius v (offset m v δ) s i*radius v (offset m v δ) s i)
    (g:=fun s=>(s+center v (offset m v δ) i)*(s+center v (offset m v δ) i)+liftSq v (offset m v δ) i)
  exact Eventually.of_forall fun s=>by simpa only [ExitPulse.normSq,sq] using ExitLine.identity h (offset m v δ) s i

lemma normalized (h : Scalene v) (m : Data) (d : δ≠0) (w : Point) (g : ℝ) (j i : Edge) :
    ExitForce.term time (rays v (offset m v δ) i)
      (k (ExitLine.parallel m v w g j i)) (k (constantPart m v w (offset m v δ) g j i)) =
      put (fun s=>summand m v w (offset m v δ) g s j i) := by
  rw [ExitForce.term,div_eq_iff (pow_ne_zero _ ((roots h m d).live i))]
  let q:=offset m v δ
  simp only [pow_succ,pow_zero,one_mul]
  apply equals (f:=fun s=>ExitLine.parallel m v w g j i*s+constantPart m v w q g j i)
    (g:=fun s=>summand m v w q g s j i*(radius v q s i*radius v q s i*radius v q s i))
  apply Eventually.of_forall
  intro s
  rw [summand,ExitForce.term,pow_succ,sq,div_mul_cancel₀ _ (mul_ne_zero
    (mul_ne_zero (no_hit h m d s i) (no_hit h m d s i)) (no_hit h m d s i))]

end
end Three.ExitRead
