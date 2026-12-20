import PoleClockLimits

/-! A rational clock must have a pole. Relating its first two coefficients. -/
namespace Three.PoleClock
noncomputable section
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Field
variable {A : Field E} {x : E} {H J : ℝ × E → ℝ} {n : ℕ}


/-- Equation after multiplication by the n-th power of inverse distance. -/
def Scaled (A : Field E) (n : ℕ) (H : ℝ × E → ℝ) (x : E) :=
  ∀ᶠ z in 𝓝 ((0:ℝ),x), 0 < z.1 →
    A.act H z + (n:ℝ) * z.1 * A.a z * H z = z.1^n

theorem Scaled.local (h : A.Scaled n H x) :
    ∀ᶠ y in 𝓝 x, A.Scaled n H y := by
  have t : Tendsto (fun y => ((0:ℝ),y)) (𝓝 x) (𝓝 ((0:ℝ),x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact t.eventually (eventually_eventually_nhds.mpr h)

theorem Scaled.leading (e : A.Scaled n H x) (k : x ∈ A.O) (a : AnalyticAt ℝ H (0,x)) :
    slope A.K (front H) x = (0:ℝ)^n := by
  have d := at_origin x
  have t : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have p := ((t.const_mul (n:ℝ)).mul ((A.ca x k).tendsto.comp d)).mul (a.continuousAt.tendsto.comp d)
  have w := (act_limit k a).add p
  rw [mul_zero,zero_mul,zero_mul,add_zero] at w
  apply tendsto_nhds_unique w
  apply (t.pow n).congr'
  filter_upwards [self_mem_nhdsWithin,d.eventually e] with s l j using (j l).symm

theorem Scaled.zero (k : x ∈ A.O) (b : Fraction A.O x H) (e : A.Scaled 0 H x) : False := by
  obtain ⟨c,_⟩ := A.turns x k
  apply one_ne_zero (α:=ℝ)
  apply b.period c
  have t : Tendsto (fun y => ((0:ℝ),y)) (𝓝 x) (𝓝 ((0:ℝ),x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have v : ∀ᶠ y in 𝓝 x, slope A.K (front H) y = 1 := by
    filter_upwards [e.local,A.op.eventually_mem k,t.eventually
      (b.analytic k).eventually_analyticAt] with y d h j
    rw [d.leading h j,pow_zero]
  exact c.near.eventually v

theorem Scaled.next (e : A.Scaled (n+1) H x) (k : x ∈ A.O)
    (a : AnalyticAt ℝ H (0,x)) (b : AnalyticAt ℝ J (0,x))
    (p : H =ᶠ[𝓝 ((0:ℝ),x)] fun w => front H w.2 + w.1 * J w) :
    slope A.K (front J) x = (0:ℝ)^n - ((n:ℝ)+1) * A.a (0,x) * H (0,x) := by
  have g := next_limit k a b p
  rw [e.leading k a,zero_pow (Nat.succ_ne_zero _)] at g
  have d := at_origin x
  have t : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  apply tendsto_nhds_unique g
  apply ((t.pow n).sub ((((A.ca x k).tendsto.comp d).const_mul ((n:ℝ)+1)).mul
    (a.continuousAt.tendsto.comp d))).congr'
  filter_upwards [self_mem_nhdsWithin,d.eventually e] with s l j
  change 0 < s at l
  have h := j l
  simp only [Nat.cast_add,Nat.cast_one,pow_succ] at h
  simp only [Function.comp_apply]
  field_simp
  linear_combination -h

end Field

end
end Three.PoleClock
