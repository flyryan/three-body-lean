module

public import Harbor.Law

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
/-- Escape from the interior of a cluster. Only the relative variables are used. -/
structure Parabolic (c : ℝ) (z w : ℝ→V ℝ) : Prop where
  radial_motion : Tendsto (swing z w (radius z)) atTop (𝓝 0)
  increasing : ∀ᶠ t in atTop, 0 < radial z w t
  concave : ∀ᶠ t in atTop, deriv (radial z w) t < 0
  escapes : Tendsto (radius z) atTop atTop
  rate : Tendsto (fun t=>radius z t^3 / t^2) atTop (𝓝 (9*c/2))
  velocity : Tendsto (fun t=>radius z t * radial z w t^2) atTop (𝓝 (2*c))
  balance : Tendsto (fun t=>t*energy w (radius z) c t) atTop (𝓝 0)

lemma Duo.arrive (p : Duo c z w g f) (s : Tendsto (swing z w (radius z)) atTop (𝓝 0)) :
    Parabolic c z w where
  radial_motion := s
  increasing := p.rising s
  concave := by
    filter_upwards [p.bending,p.down s,p.pos] with t k h b
    rw [k.deriv]
    exact div_neg_of_neg_of_pos (by linarith [p.mass]) (by positivity)
  escapes := p.escape s
  rate := p.law_limit s
  velocity := p.rate_limit s
  balance := p.equilibrium s

def triangle (u : Row ι ℝ) := ∃ o i j, (u i-u o) ⨯₃ (u j-u o) ≠ 0

theorem Exterior.outcome [Fintype ι] (p : Exterior m I q v u) (a : Pair u i j)
    (n : triangle u) (s : ∀ᶠ t in atTop, flat (q t)) (k : ¬Plane I q) :
    Parabolic (m i+m j) (Harbor.edge q i j) (Harbor.edge v i j) := by
  obtain ⟨o,l,r,n⟩:=n
  have x:=p.survey o l
  have y:=p.survey o r
  have g:=a.duo p
  exact g.arrive (opening x y n (p.locked o x y n (p.edge i j) g.pos s k)
    g.north g.runner g.step_bound g.mass g.rescale)

end Harbor
