import IsoMeanCompare

/-! The two ends force a negative parameter for any such rational mean. -/
namespace Three.IsoMean
noncomputable section
open LineValue LineTame IsoRead IsoEnds LineAverage LinePolynomial LineChart
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n d : ℕ}
  {P Q : LineValue.Point K E} {G H : E → E}
  {R z x : E} {e l A B C D X Y : K}
  {F : Fin (n+1) → E} {i : K →+* E} {j : FieldOf K →+* E}


variable [IsAlgClosed K]

theorem balance (u : Data P H R) (v : Data Q G R⁻¹) (b : Q.i=P.i)
    (small : ∀ t, SmallEnd P H R (R*F t) e)
    (large : ∀ t, Large Q G R⁻¹ (R⁻¹^2*F t) e)
    (m : Param P.i R j) (r : avg F∈j.fieldRange)
    (o : Bounded P.i R (avg F)) (a : e+80≠0) :
    ∃ f : ℚ, 0≤f ∧ 1+e/8+20*(f:K)/9=0 := by
  obtain ⟨l,X,f,g,w,h⟩ := at_zero u small
  obtain ⟨q,d⟩ := at_large v large a
  obtain ⟨A,C,k⟩ := shape u v b m r o w q
  obtain ⟨p,t⟩ := direct_read u k
  have c : C= -2 := unique v (reverse_read (A:=A) (l:=l) v (by rw [b];exact k)) d
  have y := unique u h t
  rw [w.unique p,c] at y
  exact ⟨f,g,by linear_combination -y⟩

theorem impossible {k : ℝ →+* K} {a : ℝ} (p : 0<a)
    (u : Data P H R) (v : Data Q G R⁻¹) (b : Q.i=P.i)
    (small : ∀ t, SmallEnd P H R (R*F t) (k a))
    (large : ∀ t, Large Q G R⁻¹ (R⁻¹^2*F t) (k a))
    (m : Param P.i R j) (r : avg F∈j.fieldRange)
    (o : Bounded P.i R (avg F)) : False := by
  have n : k a+80≠0 := by
    simpa only [map_add,map_ofNat] using (map_ne_zero k).mpr (show a+80≠0 by linarith)
  obtain ⟨f,g,h⟩ := balance u v b small large m r o n
  have z : (0:ℝ)≤(f:ℝ) := by exact_mod_cast g
  have w : k (1+a/8+20*(f:ℝ)/9)=0 := by simpa only [map_add,map_div₀,map_one,map_ofNat,map_mul,map_ratCast] using h
  exact (map_ne_zero k).mpr (show 1+a/8+20*(f:ℝ)/9≠0 by linarith) w

end
end Three.IsoMean
