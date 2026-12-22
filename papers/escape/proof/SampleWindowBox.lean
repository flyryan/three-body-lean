import SampleModeFinal

/-! A shrinking box in position and in the first velocity correction. -/
namespace Three.SampleWindow
noncomputable section
open RealPhase ExitPlane ImpulseSieve SampleTerm SampleTuple SampleMode Filter Topology SampleSwap SampleLimit
variable {ι : Type} {J : Ideal Phase} {n : V ℝ} {x v q : Point} {d : ℝ} {U : Point → Point} {X Z : Input ι Point}


def smallBox (t : ℝ) (x : Point) : Prop := ∀ i, (x i)^2 ≤ t

def rate (v : Point) (U : Point → Point) (t : ℝ) (x z : Point) :=
  v + t • (U x + t • z)

def accepted (J : Ideal Phase) (n : V ℝ) (d : ℝ) (v q : Point) (U : Point → Point)
    (s t : ℝ) (x z : Point) : Prop :=
  chosen J n (d • (t⁻¹ • x)) (rate v U t x z) ∧
  smallBox t (x - ExitLine.line s v q) ∧ smallBox t (t • z)

def measurable (U : Point → Point) :=
  ∀ {ι : Type} {X : Input ι Point}, Row X → Row (fun s t w => U (X s t w))

lemma box_rule (a : Row X) :
    SampleTerm.Rule (fun s t w => smallBox t (X s t w)) :=
  SampleTerm.Rule.all (P:=fun i s t w => X s t w i ^ 2 ≤ t)
    fun i => ((a i).pow 2).le Term.scale

lemma rate_rule (m : measurable U) (a : Row X) (b : Row Z) (v : Point) :
    Row (fun s t w => rate v U t (X s t w) (Z s t w)) :=
  (Row.fixed v).add (((m a).add (b.scale Term.scale)).scale Term.scale)

theorem accepting (m : measurable U) (a : Row X) (b : Row Z)
    (J : Ideal Phase) (n : V ℝ) (d : ℝ) (v q : Point) :
    SampleTerm.Rule (fun s t w => accepted J n d v q U s t (X s t w) (Z s t w)) := by
  have l : Row (ι:=ι) (fun s _ _ => ExitLine.line s v q) :=
    ((Row.fixed v).scale Term.clock).add (Row.fixed q)
  exact (encode ((a.scale Term.scale.inv).scale (Term.const d)) (rate_rule m a b v) J n).both
    ((box_rule (a.sub l)).both (box_rule (b.scale Term.scale)))

end
end Three.SampleWindow
