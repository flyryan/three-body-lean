import LineWallReal

/-! The exact algebraic reduction from the wall equations, with all additional hypotheses exposed. -/
namespace Three.LineWall
noncomputable section
open ZPlane LogPole LineValue
variable {K : Type*} [Field K] [CharZero K] {i : ℝ →+* K} {a b c w : ℝ} {U V : K}


/-- The second condition is only needed in the exceptional symmetric regime. -/
theorem no_fraction (ha : 0<a) (hb : 0<b) (hc : 0<c) (hw : 0≤w)
    (m : Means (i a) (i b) (i c) (i w) U V)
    (r : 0<w → (a-c)*(5*a-4*b+5*c)=0)
    (q : 0<w → a=c → 2*b<a → 3*w*(3*b^2+6*a*b+2*a^2)=(a-2*b)*(b+2*a)) :
    w=0 := by
  by_contra e
  have pw := lt_of_le_of_ne hw (Ne.symm e)
  have eq := symmetric ha hb hc pw m (r pw)
  subst c
  have s := small ha hb ha pw m
  have k : 2*b<a := by
    apply lt_of_mul_lt_mul_right _ ha.le
    linarith
  exact conflict ha hb pw m (q pw rfl k)

theorem reduction (ha : 0<a) (hb : 0<b) (hc : 0<c) (hw : 0≤w)
    (m : Means (i a) (i b) (i c) (i w) U V)
    (r : 0<w → (a-c)*(5*a-4*b+5*c)=0)
    (q : 0<w → a=c → 2*b<a → 3*w*(3*b^2+6*a*b+2*a^2)=(a-2*b)*(b+2*a)) :
    w=0 ∧ b*(a+c)=a*c ∧ U=i (4*(a+c)) ∧ V=i (2*(a+c)) := by
  have z := no_fraction ha hb hc hw m r q
  rw [z,map_zero] at m
  have k : i a + i b + i c ≠ 0 := by
    rw [←map_add,←map_add,map_ne_zero_iff _ i.injective]
    positivity
  obtain ⟨s,t,g⟩ := m.flat ((map_ne_zero_iff i i.injective).mpr hb.ne') k
  exact ⟨z,i.injective (by simpa only [map_mul,map_add] using s),
    by simpa only [map_mul,map_add,map_ofNat] using t,
    by simpa only [map_mul,map_add,map_ofNat] using g⟩

end
end Three.LineWall
