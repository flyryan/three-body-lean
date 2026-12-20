import FastTurnLap
import FastTurnRatio

/-! The analytic numerator and denominator of the observation difference. -/
namespace Three.FastTurn
noncomputable section
open Filter Topology Set PoleClock FastMesh FastRow
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {O U : Set E} {J : Set ℝ} {M : Submodule ℝ (ℝ → ℝ)}
variable {f g : ℝ × E → ℝ → ℝ} {x : E} {t : ℝ}
variable {a b c d P : ℝ} {K : E → E}

abbrev Twin (E : Type) := (ℝ × E) × ℝ × ℝ

def num (f g : ℝ × E → ℝ → ℝ) (w : Twin E) : ℝ :=
  f w.1 w.2.1 * g w.1 w.2.2 - f w.1 w.2.2 * g w.1 w.2.1

def den (g : ℝ × E → ℝ → ℝ) (w : Twin E) : ℝ :=
  g w.1 w.2.1 * g w.1 w.2.2

theorem first {u : ℝ} (r : Row O M f) (h : ∀ m ∈ M, AnalyticOnNhd ℝ m J)
    (i : x ∈ O) (j : t ∈ J) :
    AnalyticAt ℝ (fun w : Twin E => f w.1 w.2.1) ((0,x),t,u) :=
  (r.analytic h i j).comp (x:=(((0:ℝ),x),t,u))
    (f:=fun w : Twin E => (w.1,w.2.1))
    (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))

theorem last {u : ℝ} (r : Row O M f) (h : ∀ m ∈ M, AnalyticOnNhd ℝ m J)
    (i : x ∈ O) (j : u ∈ J) :
    AnalyticAt ℝ (fun w : Twin E => f w.1 w.2.2) ((0,x),t,u) :=
  (r.analytic h i j).comp (x:=(((0:ℝ),x),t,u))
    (f:=fun w : Twin E => (w.1,w.2.2))
    (analyticAt_fst.prod (analyticAt_snd.comp analyticAt_snd))

theorem both {u : ℝ} (r : Row O M f) (s : Row O M g)
    (h : ∀ m ∈ M, AnalyticOnNhd ℝ m J)
    (i : x ∈ O) (j : t ∈ J) (k : u ∈ J) :
    AnalyticAt ℝ (num f g) ((0,x),t,u) ∧ AnalyticAt ℝ (den g) ((0,x),t,u) := by
  have a := first (u:=u) r h i j
  have b := last (t:=t) r h i k
  have p := first (u:=u) s h i j
  have q := last (t:=t) s h i k
  exact ⟨(a.mul q).sub (b.mul p),p.mul q⟩

def bracket (F G : Twin E → ℝ) (x v : Twin E) :=
  fderiv ℝ F x v * G x - F x * fderiv ℝ G x v

def released (c : ℝ) (K : E → E) (x : E) : Twin E := ((0,c • K x),1,1)

def Sliding (c : ℝ) (K : E → E) (x : E) (J : Set ℝ)
    (f g : ℝ × E → ℝ → ℝ) :=
  ∀ᶠ y in 𝓝 x, ∀ t ∈ J, ∀ u ∈ J,
    bracket (num f g) (den g) ((0,y),t,u) (released c K y) = 0

end
end Three.FastTurn
