import SampleModeFrame

/-! Express the choice of motion and all phase constraints by finitely many polynomial equations. -/
namespace Three.SampleMode
noncomputable section
open RealPhase ExitPlane ImpulseSieve SampleTerm SampleTuple ExitNormal RealPhase.Data
variable {ι : Type} {n : V ℝ} {x v : Point} {r : Snapshot} {X Y : Input ι Point}


theorem flat_rule {N : Input ι (V ℝ)} (a : Row N) (b : Row X) :
    SampleTerm.Rule (fun s t u => flat (N s t u) (X s t u)) :=
  (((b.edge .x).dot a).eq (Term.const 0)).both (((b.edge .y).dot a).eq (Term.const 0))

theorem branch (a : Row X) (b : Row Y) (n : V ℝ) :
    SampleTerm.Rule (fun s t u => mode n (X s t u) (Y s t u)) := by
  by_cases e : n=0
  · simp only [mode,e,ite_eq_left]
    exact (flat_rule ((b.edge .x).cross (b.edge .y)) a).deny
  simp only [mode,ite_eq_right e]
  exact (flat_rule (Row.fixed n) a).both (flat_rule (Row.fixed n) b)

def chosen (J : Ideal Phase) (n : V ℝ) (x v : Point) :=
  (Apart x ∧ J ≤ RingHom.ker (RealPhase.observe (x,v))) ∧ mode n x v

theorem encode (a : Row X) (b : Row Y) (J : Ideal Phase) (n : V ℝ) :
    SampleTerm.Rule (fun s t u => chosen J n (X s t u) (Y s t u)) :=
  (SampleTuple.equations a b J).both (branch a b n)

end
end Three.SampleMode
