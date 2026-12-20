import PoleClockPeel

/-! The radial correction has nonzero mean around the limiting ellipse. -/
namespace Three.PoleClock
noncomputable section
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Field
variable {A : Field E} {x : E} {H J : ℝ × E → ℝ} {n : ℕ}


def Residue (A : Field E) (J : ℝ × E → ℝ) (x : E) :=
  ∀ᶠ w in 𝓝 ((0:ℝ),x), 0 < w.1 → A.act J w =
    1 - A.a w * A.ρ w.2 - w.1 * fderiv ℝ A.ρ w.2 (A.B w)

theorem Residue.leading (h : A.Residue H x) (k : x ∈ A.O)
    (u : AnalyticAt ℝ H (0,x)) : slope A.K (front H) x = 0 := by
  have l := at_origin x
  have w := ((A.ca _ k).tendsto.comp l).mul_const (A.ρ x)
  have r := (fderiv ℝ A.ρ x).continuous.continuousAt.tendsto.comp ((A.cb _ k).tendsto.comp l)
  have t : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have v := ((tendsto_const_nhds (x:=(1:ℝ))).sub w).sub (t.mul r)
  rw [A.inv _ k,sub_self,zero_mul,sub_zero] at v
  apply tendsto_nhds_unique (act_limit k u)
  apply v.congr'
  filter_upwards [self_mem_nhdsWithin,l.eventually h] with _ b a using (a b).symm

theorem Residue.next (h : A.Residue H x) (k : x ∈ A.O)
    (u : AnalyticAt ℝ H (0,x)) (v : AnalyticAt ℝ J (0,x))
    (p : H =ᶠ[𝓝 ((0:ℝ),x)] fun w => front H w.2 + w.1 * J w) :
    slope A.K (front J) x = -(A.j x * A.ρ x) := by
  have g := next_limit k u v p
  rw [h.leading k u] at g
  have l := at_origin x
  have q := ((A.asym _ k).tendsto_slope_zero_right.mul_const (A.ρ x)).neg
  have r := (fderiv ℝ A.ρ x).continuous.continuousAt.tendsto.comp ((A.cb _ k).tendsto.comp l)
  have t := q.sub r
  rw [A.rest _ k,sub_zero] at t
  apply tendsto_nhds_unique g
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin,l.eventually h] with s b a
  rw [a b]
  change 0 < s at b
  simp only [Function.comp_apply,zero_add,smul_eq_mul]
  field_simp
  linear_combination A.inv x k

theorem Residue.impossible (h : A.Residue H x) (k : x ∈ A.O)
    (b : Fraction A.O x H) : False := by
  obtain ⟨c,d⟩ := A.turns _ k
  obtain ⟨J,j,p⟩ := b.tail k
  have r : Tendsto (fun y => ((0:ℝ),y)) (𝓝 x) (𝓝 ((0:ℝ),x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have w : ∀ᶠ y in 𝓝 x, slope A.K (front J) y = -(A.j y * A.ρ y) := by
    filter_upwards [r.eventually (eventually_eventually_nhds.mpr h),A.op.eventually_mem k,
      r.eventually (b.analytic k).eventually_analyticAt,r.eventually (j.analytic k).eventually_analyticAt,
      r.eventually p.eventuallyEq_nhds] with y u q l t m using
        Residue.next u q l t m
  have v : -(A.j x * A.ρ x) = 0 := by
    apply j.period c
    filter_upwards [c.near.eventually w] with t a
    have g : A.ρ (c.point t) = A.ρ x := by
      apply mul_left_cancel₀ (A.ak _ k)
      rw [A.inv _ k,←(d t).1,A.inv _ (c.inside t)]
    rwa [(d t).2,g] at a
  exact (neg_ne_zero.mpr (mul_ne_zero (A.effect _ k) (right_ne_zero_of_mul
    (show A.a (0,x) * A.ρ x ≠ 0 by rw [A.inv _ k];exact one_ne_zero)))) v

end Field

end
end Three.PoleClock
