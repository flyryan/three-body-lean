module

public import Tilt.Trigger
public import Tilt.Pole
public import Tilt.Zero
public import Tilt.Mixed

/-! The reduced differential system has no solution with a varying edge. -/
@[expose] public section
noncomputable section
namespace Tilt
open Place
variable {F : Type} [Field F] [Algebra ℝ F] {D : Derivation ℤ F F}
  {R w : F} {K : ℝ} {i j k : Edge F}

theorem Motion.exclusion (l : Motion D R w K i j k) (gen : Spans R w i j k)
    (hd : D i.d ≠ 0) : False := by
  obtain ⟨P,U⟩ := l.trigger gen hd
  let g : Ground P := ⟨_, P.specialized _ U.inside⟩
  obtain ⟨⟨x,a⟩,⟨y,b⟩⟩ := l.reg g U.zero U.tame
  rcases U.tame with tg | ns
  · exact l.transverse g U.zero tg
  obtain ⟨s⟩ := ns
  by_cases nx : x = 0
  · exact l.pole_R g s (a.change nx) b U.zero
  have v : Vanishing P i x (y/x) := ⟨a,nx,b.div0 a nx,U.zero⟩
  by_cases nh : y/x = 0
  · rw [nh] at v
    exact l.zero_R g s v
  · exact l.unit g s v nh

end Tilt
