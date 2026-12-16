module

public import ThreeBody.SpatialRadialLimitSource

/-! # The singular and regular rows of the central equation -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact
namespace ContactSeries.Lift
namespace RadialLimit
open Program
variable {n k : ℕ}

lemma driving (hn : 0<n) : core n=3*a n+correction a p n/n := by
  rw [←low n,←alpha hn]
  unfold core
  rw [now hn]
  change ((3:ℕ):ℝ)*_+_=_
  push_cast
  rfl

lemma force (hn : 0<n) : core n= -2*p n := by
  rw [inverse hn,driving hn]
  have ht : (n:ℝ)≠0 := by positivity
  field_simp
  ring

lemma prescribed : a 2= -1 := by
  rw [←alpha (by decide : 0<2)]
  simp only [Program.primary]
  rfl

lemma regular (hn : 0<n) (he : n≠2) :
    a n=2*(h n+correction a p n/n+mid core a n)/((n:ℝ)*(n+1)-6) := by
  have ht : middle (book raw (n-1)) n Layer.tilt Layer.b=0 := by
    rw [middle_eq]
    exact (mid_zero _ n).2
  have hx := alpha hn
  simp only [Program.primary,ite_eq_right he] at hx
  rw [quotient_real] at hx
  simp only [Engine.mul,Engine.num,Engine.add,source_h hn,low,source_tilt hn,zero_mul,
    add_zero,ht,middle_eq] at hx
  push_cast at hx
  exact hx.symm

lemma first : a 1=0 := by
  have hd := regular (by decide : 0<1) (by decide)
  have hh : h 1=0 := by norm_num [spin_eq (by decide : 0<1),mid]
  rw [hh] at hd
  norm_num [mid,correction] at hd
  exact hd

lemma motion (hn : 0<n) :
    (n:ℝ)*d n=h n-d n+core n+mid core a n := by
  rw [momentum hn,driving hn]
  by_cases he : n=2
  · subst n
    have ht : h 2=0 := by
      rw [spin_eq (by decide)]
      norm_num [mid,momentum (by decide : 0<1),first]
    norm_num [mid,correction,first,ht]
    ring
  have ht : (n:ℝ)*(n+1)-6≠0 := by
    have h₁ : (n:ℝ)≠2 := by exact_mod_cast he
    have h₂ : (n:ℝ)+3≠0 := by positivity
    rw [show (n:ℝ)*(n+1)-6=(n-2:ℝ)*(n+3) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr h₁) h₂
  have hu := (eq_div_iff ht).mp (regular hn he)
  linarith only [hu]

end RadialLimit
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
