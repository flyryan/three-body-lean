import PoleClockScaled

/-! A first-order balance and the only possible coefficient of the simple pole. -/
namespace Three.PoleClock
noncomputable section
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Field
variable {A : Field E} {x : E} {H J : ℝ × E → ℝ} {n : ℕ}


/-- Order zero enforces constancy on each periodic orbit. The first-order
equation then has constant drift. Its vanishing fixes the leading coefficient. -/
theorem Scaled.balance (k : x ∈ A.O) (q : Fraction A.O x H) (e : A.Scaled (n+1) H x) :
    ((n:ℝ)+1) * A.a (0,x) * H (0,x) = (0:ℝ)^n := by
  obtain ⟨c,r⟩ := A.turns _ k
  obtain ⟨J,j,p⟩ := q.tail k
  have t : Tendsto (fun y => ((0:ℝ),y)) (𝓝 x) (𝓝 ((0:ℝ),x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have d := q.analytic k
  have h : ∀ᶠ y in 𝓝 x, slope A.K (front H) y = 0 := by
    filter_upwards [e.local,A.op.eventually_mem k,t.eventually d.eventually_analyticAt] with y a b h
    rw [a.leading b h,zero_pow (Nat.succ_ne_zero _)]
  have w : ∀ᶠ y in 𝓝 x, slope A.K (front J) y =
      (0:ℝ)^n - ((n:ℝ)+1) * A.a (0,y) * H (0,y) := by
    filter_upwards [e.local,A.op.eventually_mem k,t.eventually d.eventually_analyticAt,
      t.eventually (j.analytic k).eventually_analyticAt,t.eventually p.eventuallyEq_nhds]
      with y a b h g l using a.next b h g l
  apply Eq.symm
  apply sub_eq_zero.mp
  apply j.period c
  filter_upwards [c.near.eventually w,c.still (front_at d) h] with y a b
  change H (0,c.point y) = H (0,x) at b
  rwa [(r y).1,b] at a

theorem Scaled.first (k : x ∈ A.O) (q : Fraction A.O x H) (e : A.Scaled 1 H x) :
    H (0,x) = A.ρ x := by
  have b := Scaled.balance (n:=0) k q e
  rw [pow_zero,Nat.cast_zero,zero_add,one_mul] at b
  exact mul_left_cancel₀ (A.ak _ k) (b.trans (A.inv _ k).symm)

theorem Scaled.higher (k : x ∈ A.O) (q : Fraction A.O x H) (e : A.Scaled (n+2) H x) :
    H (0,x) = 0 := by
  have b := Scaled.balance (n:=n+1) k q e
  rw [zero_pow (Nat.succ_ne_zero _)] at b
  exact (mul_eq_zero.mp b).resolve_left (mul_ne_zero (by positivity) (A.ak _ k))

end Field

end
end Three.PoleClock
