module

public import ThreeBody.SpaceRarityStrips

/-! # Strict variation of the reciprocal ratio -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
def trend (a n r t d : ℝ) :=
  let v := skew t d
  let w := (force a n r t d).u/den t d
  (2*a*c₀ t+n*c₁ t)*w-4*a*n*(c₀ t+c₁ t*v)+(n-2*a*v)*(force a n r t d).v

/-- The numerator of the derivative factors out the offset itself. This
avoids cancellation when the offset is small. -/
lemma trend_eq (a n r t d : ℝ) (hp : 0<pivot a n r t d) :
    pivot a n r t d*(rate a n r t d).w = r*trend a n r t d := by
  let b := (force a n r t d).u/den t d
  let u := (rate a n r t d).u
  have hu : pivot a n r t d*u=2*a*(lever n r t*b+n*(force a n r t d).v)-4*a*r*n := by
    unfold u rate solve
    simp only
    rw [mul_div_cancel₀ _ hp.ne']
    simp only [b,force]
    ring
  change pivot a n r t d*(c₀ t*u+c₁ t*(skew t d*u+b)+(force a n r t d).v)=_
  unfold trend
  change _ = r*((2*a*c₀ t+n*c₁ t)*b-4*a*n*(c₀ t+c₁ t*skew t d)+
    (n-2*a*skew t d)*(force a n r t d).v)
  simp only [pivot,lever] at hu ⊢
  linear_combination (c₀ t+c₁ t*skew t d)*hu
end Arc

namespace Hull
variable {A T D : Hull} {k t : ℝ}

lemma Inputs.trend_ok (h : Inputs k t A T D) :
    (trend A (bshare A T D) (locationBox A T D) T D).holds
      (Arc.trend (Arc.axis k t) (Arc.mate k t) (Arc.location k t) t (k*t)) := by
  have hv := skew_ok h.time h.angle h.denom
  have h₀ := c₀_ok h.time
  have h₁ := c₁_ok h.time
  have hf := force_ok h.mean h.mate h.press h.time h.angle
  have hw := div_ok hf.u (den_ok h.time h.angle) h.denom
  have hh := times_ok (num 2) h.mean
  exact plus_ok (sub_ok (times_ok (plus_ok (times_ok hh h₀) (times_ok h.mate h₁)) hw)
    (times_ok (times_ok (times_ok (num 4) h.mean) h.mate) (plus_ok h₀ (times_ok h₁ hv))))
    (times_ok (sub_ok h.mate (times_ok hh hv)) hf.v)

end Hull

namespace Arc
open Set
variable {k t : ℝ}

lemma Zone.offset_gain (h : Zone k t) (hh : t≤19/2048 ∨ k∈Icc (19/2) (21/2) ∧ t≤21/2048) :
    0<(velocity k t).w := by
  obtain ⟨A,T,D,i,hi⟩ := h.screened (skip:=Hull.far) (test:=Hull.grows) cert_gainT (by
    intro T D ht' hd
    rw [Hull.far]
    rcases hh with hs|⟨hk,hs⟩
    · rw [(Hull.mark 2048 19 ht').not_above (by linarith only [hs])]
      rfl
    rw [Hull.after ht' hd h.pos hk.1,Hull.through ht' hd h.pos hk.2,
      (Hull.mark 2048 21 ht').not_above (by linarith only [hs])]
    exact Bool.and_false _)
  apply pos_of_mul_pos_right _ h.pivotal.le
  rw [velocity,trend_eq _ _ _ _ _ h.pivotal]
  exact mul_pos h.pressure.1 (i.trend_ok.above hi)

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
