import ExitAlongRank

/-! Positive radii of the scalene free line select consistent signs. -/
namespace Three.ExitAlong
noncomputable section
open Filter Topology ExitAlphabet ExitGerm ExitFour ExitPrimitive ExitLift
variable {ι : Type} [Fintype ι] {p : ι → Expr} {l : Edge}
  {r : ℝ → Edge → ℝ} {z : ℝ → ι → ℝ} {a b : Edge → ℝ}


open RealPhase ExitLine ExitPlane
variable {m : Data} {v q : Point} {δ : ℝ}

lemma consistent (h : Scalene v) (q : Point) :
    same (center v q) (liftSq v q) (ExitRead.image (radius v q)) := by
  intro i j u w
  apply equals (f:=fun s=>radius v q s i) (g:=fun s=>radius v q s j)
  apply Eventually.of_forall
  intro s
  have e : radius v q s i ^2=radius v q s j ^2 := by rw [identity h,identity h,u,w]
  have pos (t : Edge) : 0≤radius v q s t := by
    unfold radius RealPhase.dist
    exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact (sq_eq_sq₀ (pos i) (pos j)).mp e

theorem scalene (h : Scalene v) (m : Data) (d : δ≠0)
    (o : isolated l (center v (offset m v δ))) (rank : spans l p)
    (g : rates (radius v (offset m v δ)) (center v (offset m v δ)) p z) :
    free z :=
  detect (ExitRead.roots h m d) o (consistent h _) rank g

theorem any_center (h : Scalene v) (m : Data) (d : δ≠0)
    (rank : ∀ l,spans l p)
    (g : rates (radius v (offset m v δ)) (center v (offset m v δ)) p z) :
    free z := by
  obtain ⟨l,u⟩:=ExitLine.distinct h m d
  exact scalene h m d (l:=l) (fun e n=>u e n.symm) (rank l) g

end
end Three.ExitAlong
