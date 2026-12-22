import IsoMeanDigit

/-! Both differential readings of one common mean. -/
namespace Three.IsoMean
noncomputable section
open LineValue LineTame IsoRead IsoEnds LineAverage LinePolynomial LineChart
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n d : ℕ}
  {P Q : LineValue.Point K E} {G H : E → E}
  {R z x : E} {e l A B C D X Y : K}
  {F : Fin (n+1) → E} {i : K →+* E} {j : FieldOf K →+* E}


theorem at_zero (u : Data P H R) (s : ∀ t, SmallEnd P H R (R*F t) e) :
    ∃ (l X : K) (f : ℚ), 0≤f ∧ Value P ((R*avg F-P.i l)/R) X ∧
      Digit P H R (R*avg F) 3 (1+e*X/16-20*(f:K)/9) := by
  choose L W f p _ _ v g using fun t => IsoEnds.at_zero u (s t)
  have r := LineAverage.values v
  rw [avg_div,avg_sub,avg_mul,←avg_map] at r
  have w := digits u g
  rw [avg_mul,avg_sub,avg_add,avg_const,avg_div,avg_mul,avg_div,avg_mul,LineAverage.cast] at w
  exact ⟨_,_,_,(LineAverage.nonnegative p).1,r,w⟩

theorem at_large (u : Data Q G R⁻¹) (s : ∀ t, Large Q G R⁻¹ (R⁻¹^2*F t) e)
    (a : e+80≠0) : Value Q (R⁻¹^2*avg F) 2 ∧ Digit Q G R⁻¹ (R⁻¹^2*avg F) 2 (-2) := by
  have h := LineAverage.values (fun t => (IsoEnds.infinity u (s t) a).1)
  have b := digits u (fun t => (IsoEnds.infinity u (s t) a).2)
  rw [avg_mul,avg_const] at h b
  exact ⟨h,b⟩

end
end Three.IsoMean
