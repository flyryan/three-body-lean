import FastMeshFinal

/-! Finite expansions in observation functions with a uniform choice of span. -/
namespace Three.FastRow
noncomputable section
open Filter Topology Set PoleClock
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {O U : Set E} {J : Set ℝ} {M : Submodule ℝ (ℝ → ℝ)}
variable {f g : ℝ × E → ℝ → ℝ} {x : E} {t : ℝ}

/-- Finite sums of analytic chart coefficients times curves in a fixed span. -/
inductive Row (O : Set E) (M : Submodule ℝ (ℝ → ℝ)) :
    (ℝ × E → ℝ → ℝ) → Prop
  | pure {u : ℝ × E → ℝ} {v : ℝ → ℝ} (s : Ready O u) (r : v ∈ M) :
      Row O M (fun z t => u z * v t)
  | add {f g : ℝ × E → ℝ → ℝ} (l : Row O M f) (r : Row O M g) :
      Row O M (fun z t => f z t + g z t)

theorem Row.mem (a : Row O M f) (z : ℝ × E) : f z ∈ M := by
  induction a with
  | @pure u v s r => exact M.smul_mem (u z) r
  | add _ _ l r => exact M.add_mem l r

theorem Row.slice (a : Row O M f) (t : ℝ) : Ready O (fun z => f z t) := by
  induction a with
  | pure s _ => exact s.mul (.const _)
  | add _ _ l r => exact l.add r

theorem Row.scale {u : ℝ × E → ℝ} (a : Row O M f) (j : Ready O u) :
    Row O M (fun z t => f z t * u z) := by
  induction a with
  | @pure w v s r =>
    convert Row.pure (s.mul j) r using 1
    ext z t
    exact mul_right_comm _ _ _
  | add _ _ l r => simpa only [add_mul] using l.add r

theorem Row.sub (a : Row O M f) (b : Row O M g) :
    Row O M (fun z t => f z t - g z t) := by
  simpa only [mul_neg_one,sub_eq_add_neg] using a.add (b.scale (.const (-1)))

theorem Row.analytic (a : Row O M f) (c : ∀ h ∈ M, AnalyticOnNhd ℝ h J)
    (i : x ∈ O) (k : t ∈ J) :
    AnalyticAt ℝ (fun z : (ℝ × E) × ℝ => f z.1 z.2) ((0,x),t) := by
  induction a with
  | pure s r =>
    exact ((s.analytic i).comp (x:=(((0:ℝ),x),t)) (f:=Prod.fst) analyticAt_fst).mul
      ((c _ r _ k).comp (x:=(((0:ℝ),x),t)) (f:=Prod.snd) analyticAt_snd)
  | add _ _ l r => exact l.add r

theorem Row.anchored (a : Row O M f) (b : Row O M g) (u : ℝ) :
    Row O M (fun z t => f z t * g z u - g z t * f z u) :=
  (a.scale (b.slice u)).sub (b.scale (a.slice u))

end
end Three.FastRow
