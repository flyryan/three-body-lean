module

public import ThreeBody.SpatialRadialLimitRows

/-! # Vanishing exterior forces and radial equations for every order -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact
namespace ContactSeries.Lift
namespace RadialLimit
open Program
variable {n k : ℕ}

lemma low (n : ℕ) : (source raw (book raw (n-1)) n).low=correction a p n/n := by
  simp only [source,Engine.add,Engine.mul,Engine.sub,Engine.num,Engine.byNat,adjust_eq]
  change _ + (_:ℝ) * 0 * _ = _
  rw [mul_zero,zero_mul,add_zero]

lemma no_tilt (n : ℕ) : tilt n=0 := by
  by_cases hn : n=0
  · subst n
    exact zero.2.2.2.2.2
  unfold tilt
  rw [now (by omega)]
  change (_:ℝ) * 0 * lag _ _ _ _=0
  rw [mul_zero,zero_mul]

lemma mid_zero (b : Coeff) (n : ℕ) :
    middle (book raw (n-1)) n Layer.tilt Layer.e=0 ∧ mid tilt b n=0 := by
  rw [middle_eq]
  change mid tilt _ n=0 ∧ _
  simp [mid,no_tilt]

lemma spin_eq (hn : 0<n) :
    h n=2*mid core d n/(n+2) := by
  unfold h
  rw [now hn]
  change (((2:ℕ):ℝ)*middle (book raw (n-1)) n Layer.core Layer.d +
    ((2:ℕ):ℝ)*middle (book raw (n-1)) n Layer.tilt Layer.e)/((n+2:ℕ):ℝ)=_
  rw [(mid_zero a n).1,mul_zero,add_zero,middle_eq]
  push_cast
  rfl

lemma source_h (hn : 0<n) : (source raw (book raw (n-1)) n).h=h n := by
  unfold h
  rw [now hn]
  rfl

lemma source_tilt (hn : 0<n) : (source raw (book raw (n-1)) n).tilt=0 := by
  have ht := no_tilt n
  unfold tilt at ht
  rw [now hn] at ht
  exact ht

lemma alpha (hn : 0<n) : (Program.primary raw (book raw (n-1)) n
    (source raw (book raw (n-1)) n)).a=a n := by
  unfold a
  rw [now hn]
  rfl

lemma momentum (hn : 0<n) : d n=(n:ℝ)*a n/2 := by
  rw [←alpha hn]
  unfold d
  rw [now hn]
  change _/((2:ℕ):ℝ)=_
  push_cast
  rfl

lemma inverse (hn : 0<n) : p n=-(3/2:ℝ)*a n-correction a p n/(2*n) := by
  rw [←alpha hn]
  unfold p
  rw [now hn]
  change ((((0:ℕ):ℝ) - ((3:ℕ):ℝ)/((2:ℕ):ℝ))*_) -
    adjust (book raw (n-1)) n Layer.a Layer.p/((2*n:ℕ):ℝ) = _
  rw [adjust_eq,Nat.cast_zero,zero_sub]
  push_cast
  rfl

end RadialLimit
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
