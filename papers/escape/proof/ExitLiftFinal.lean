import ExitLiftIsolate

/-! First primitives and a transverse second primitive on every scalene reference flight. -/
namespace Three.ExitLift
noncomputable section
open RealPhase ZPlane LogPole LinePole ExitPulse ExitForce ExitRate ExitPlane 
variable {E : Type} [Field E] [CharZero E] {s x y z : E} {D W : E → E} {k : ℝ →+* E}
  {r P Q : Edge → E} {a b c u w : Edge → ℝ} {F G : Edge → Edge → ℝ}


def response (k : ℝ →+* E) (D : E → E) (s : E) (r P : Edge→E) (m : Data)
    (v w q : Point) (h : ℝ) :=
  projected k D s r P (ExitLine.parallel m v w h) (ExitLine.constantPart m v w q h)

theorem leading {v : Point} {m : Data} {δ g : ℝ}
    (h : Clock k D s) (l : Scalene v) (d : δ≠0) (n : g≠0)
    (p : Roots k s r (ExitLine.center v (offset m v δ)) (ExitLine.liftSq v (offset m v δ)))
    (f : response k D s r P m v v (offset m v δ) g) :
    ¬rigid D s (read k (blade (ImpulseSieve.speed v) (ExitPlane.slope v (offset m v δ))) P) :=
  moved h p f (ExitLine.distinct l m d) (ExitLine.survives l m d n)

theorem rates {v w : Point} {m : Data} {δ g : ℝ}
    (h : Clock k D s)
    (p : Roots k s r (ExitLine.center v (offset m v δ)) (ExitLine.liftSq v (offset m v δ)))
    (f : response k D s r P m v w (offset m v δ) g) :
    ∀ c,rigid D s (D (read k c P)) :=
  weighted_rate h p f

end
end Three.ExitLift
