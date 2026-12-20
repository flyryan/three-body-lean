module

public import ParabolicEscape.Confined

@[expose] public section
noncomputable section
namespace ParabolicEscape
open Set Filter Topology Outbound
open scoped NNReal ContDiff
open Metric MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {h k : ℝ → E} {a d s t : ℝ}

/-- The independent variable is the inverse sixth root of time.
Here G is the acceleration still unaccounted for, divided by s^15. -/
structure Control (G : ℝ → E → E) (a : ℝ) : Prop where
  pos : 0<a
  cont : ∀ h : ℝ→E, UnitPath h → ContinuousOn (fun s=>G s (h s)) (Icc 0 a)
  bound : ∀ s∈Icc 0 a, ∀ x, ‖x‖≤1 → ‖G s x‖≤3/4
  lip : ∀ s∈Icc 0 a, ∀ x y, ‖x‖≤1 → ‖y‖≤1 → dist (G s x) (G s y) ≤ dist x y/2

variable {G : ℝ → E → E}

def update (G : ℝ→E→E) (h : ℝ→E) (s:ℝ) :=
  (36:ℝ) • mean 2 (mean 8 (fun u=>G u (h u))) s

omit [CompleteSpace E] in
lemma bounded (c : Control G a) (f : UnitPath h) :
    ContinuousOn (update G h) (Icc 0 a) ∧ ∀ s∈Icc 0 a, ‖update G h s‖ ≤ 1 := by
  refine ⟨continuousOn_const.smul
    (mean_cont _ (mean_cont _ (c.cont h f) c.pos.le) c.pos.le),?_⟩
  intro s p
  have w:=mean_bound (h:=mean 8 (fun u=>G u (h u))) 2 p.1 (d:=(3/4)/((8:ℝ)+1))
    fun t i=>mean_bound (h:=fun u=>G u (h u)) 8 i.1
      fun u j=>c.bound u ⟨j.1,j.2.trans (i.2.trans p.2)⟩ _ (f.2 _)
  rw [update,norm_smul,Real.norm_eq_abs]
  norm_num at w ⊢
  linarith only [w]

omit [CompleteSpace E] in
lemma compare (c : Control G a) (f : UnitPath h) (g : UnitPath k)
    (w : ∀ t,dist (h t) (k t)≤d) (p : s∈Icc 0 a) :
    dist (update G h s) (update G k s) ≤ 2/3*d := by
  have b (t) (l:t∈Icc 0 a) := mean_gap 8 (c.cont _ f) (c.cont _ g) l
    (d:=d/2) (fun u i=>(c.lip u i _ _ (f.2 u) (g.2 u)).trans (by gcongr;exact w u))
  have v:=mean_gap 2 (mean_cont 8 (c.cont _ f) c.pos.le)
    (mean_cont 8 (c.cont _ g) c.pos.le) p b
  rw [update,update,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,←dist_eq_norm]
  norm_num at v ⊢
  linarith only [v]

theorem exists_fixed (c : Control G a) :
    ∃ h, UnitPath h ∧ ∀ s∈Icc 0 a, h s = update G h s := by
  exact two_thirds c.pos (update G) (fun _=>bounded c)
    fun _ _ f g _ _ d _ p => compare c f g d p

end ParabolicEscape
