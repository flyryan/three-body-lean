import PoleClockSeries

/-! The removable quotients needed to look at the first two coefficients. -/
namespace Three.PoleClock
noncomputable section
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {O : Set E} {f g : ℝ × E → ℝ} {x : E}


theorem Ready.freeze (a : Ready O f) : Ready O (fun z => f (0,z.2)) := .base a.front

def Remainder (O : Set E) (f g : ℝ × E → ℝ) :=
  ∀ x ∈ O, ∀ᶠ z in 𝓝 ((0:ℝ),x), f z = f (0,z.2) + z.1 * g z

/-- Removing a constant term and dividing by the small parameter keeps
the expression in the same class, with its value at zero filled in. -/
theorem Ready.tail (h : Ready O f) : ∃ g, Ready O g ∧ Remainder O f g := by
  induction h with
  | base u =>
    exact ⟨_, .const 0, fun _ _ => Eventually.of_forall fun z => by ring⟩
  | par =>
    exact ⟨_, .const 1, fun _ _ => Eventually.of_forall fun z => by ring⟩
  | add _ _ u v =>
    obtain ⟨f,a,d⟩ := u
    obtain ⟨g,b,e⟩ := v
    refine ⟨_,a.add b,fun x k => ?_⟩
    filter_upwards [d x k,e x k] with z r s
    rw [r,s]
    ring
  | mul a b u v =>
    obtain ⟨f,c,d⟩ := u
    obtain ⟨g,j,e⟩ := v
    refine ⟨_,(c.mul b).add (a.freeze.mul j),fun x k => ?_⟩
    filter_upwards [d x k,e x k] with z r s
    rw [r,s]
    ring
  | @inv f a h u =>
    obtain ⟨g,b,e⟩ := u
    refine ⟨_,(b.neg.mul (a.inv h)).mul (a.freeze.inv h),fun x k => ?_⟩
    filter_upwards [e x k,(a.analytic k).continuousAt.eventually_ne (h _ k),
      (a.freeze.analytic k).continuousAt.eventually_ne (h _ k)] with z r b c
    field_simp
    linear_combination -r
  | @sqrt f a h u =>
    obtain ⟨g,b,e⟩ := u
    have t := a.sqrt h
    refine ⟨_,b.div (t.add t.freeze) (fun v w =>
      (add_pos (Real.sqrt_pos.2 (h v w)) (Real.sqrt_pos.2 (h v w))).ne'),fun x k => ?_⟩
    filter_upwards [e x k,(a.analytic k).continuousAt.eventually (lt_mem_nhds (h _ k)),
      (a.freeze.analytic k).continuousAt.eventually (lt_mem_nhds (h _ k))] with z r b c
    change 0 < f z at b
    change 0 < f (0,z.2) at c
    have d := add_pos (Real.sqrt_pos.2 b) (Real.sqrt_pos.2 c)
    field_simp
    linear_combination Real.sq_sqrt b.le - Real.sq_sqrt c.le + r

end
end Three.PoleClock
