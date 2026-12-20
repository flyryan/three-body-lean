import TailKernelAverage

/-! An analytic local choice of the whole small path for a finite polynomial vector field. -/
namespace Three.FastAnalytic
noncomputable section
open Filter Topology Set RealPhase TailKernel MvPolynomial
variable {σ : Type} [Fintype σ] {I : Set ℝ} {t s : ℝ}
variable {x : ℝ → σ → ℝ} {v : σ → MvPolynomial σ ℝ}


def areaMap (f : Seg) : Seg := coordR * avg 1 f

lemma area_at {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : Y → Seg} {y : Y} (h : AnalyticAt ℝ F y) :
    AnalyticAt ℝ (fun a => areaMap (F a)) y :=
  (analyticAt_const (v:=coordR)).mul (((avg 1).analyticAt _).comp h)

lemma area_eq (f : Seg) (r : J) : areaMap f r = area f r := by
  change (r:ℝ) * avg 1 f r = _
  rw [avg_value,one_mul,stretch]

def form (f : MvPolynomial σ ℝ) (u : σ → Seg) : Seg :=
  aeval u f

omit [Fintype σ] in
lemma form_value (f : MvPolynomial σ ℝ) (u : σ → Seg) (r : J) :
    form f u r = eval (fun i => u i r) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [form,aeval_C,eval_C]; rfl
  | add f g a b => simp only [form] at *; rw [map_add,ContinuousMap.add_apply,a,b,map_add]
  | mul_X f i h =>
    simp only [form] at *
    rw [map_mul,aeval_X,ContinuousMap.mul_apply,h,map_mul,eval_X]

lemma form_at {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {y : Y}
    {u : Y → σ → Seg} (h : AnalyticAt ℝ u y) (f : MvPolynomial σ ℝ) :
    AnalyticAt ℝ (fun p => form f (u p)) y := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [form,aeval_C]; exact analyticAt_const
  | add f g a b => simp only [form] at *; simp only [map_add]; exact a.add b
  | mul_X f i a =>
    simp only [form] at *
    simp only [map_mul,aeval_X]
    exact a.mul (PathForce.coord h i)

def operator (v : σ → MvPolynomial σ ℝ) (w : ℝ × (σ → Seg)) : σ → Seg :=
  fun i => areaMap (form (v i) w.2)

theorem implicit (v : σ → MvPolynomial σ ℝ) (a : σ → Seg) :
    ∃ y : ℝ → σ → Seg, AnalyticAt ℝ y 0 ∧
      ∀ᶠ w in 𝓝 ((0:ℝ),a), w.2 = a + w.1 • operator v w → w.2 = y w.1 := by
  have k : AnalyticAt ℝ (operator v) (0,a) := by
    apply PathForce.build
    intro i
    exact area_at (form_at analyticAt_snd (v i))
  obtain ⟨y,b,_,_,p⟩ := ImplicitAnalytic.small (b:=fun _ : ℝ => a)
    (k:=id) (x:=0) analyticAt_const analyticAt_id rfl k
  exact ⟨y,b,p⟩

end
end Three.FastAnalytic
