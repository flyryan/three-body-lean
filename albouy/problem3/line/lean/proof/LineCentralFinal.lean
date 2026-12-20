import LineCentralExist

/-! Compatibility of the global integer balance with all the local orders at a positive root. -/
namespace Three.LineCentral
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineTrial LineAverage LineChart LinePolynomial LineBranch LineMean LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D : E → E} {s z x : E} {i : K →+* E} {a b c t : ℝ} {w : ℚ}
  {U V : K} {F X A : Fin (n+1) → E} {k : ℝ →+* K}


omit [CharZero K] in
theorem positive (ha : 0<a) (hb : 0<b) (hc : 0<c) (k : ℝ →+* K) :
    Weights (k a) (k b) (k c) := by
  constructor
  · exact (map_ne_zero k).mpr ha.ne'
  · exact (map_ne_zero k).mpr hb.ne'
  · exact (map_ne_zero k).mpr hc.ne'
  · rw [←map_add,map_ne_zero_iff _ k.injective]; positivity
  · rw [←map_add,map_ne_zero_iff _ k.injective]; positivity
  · rw [←map_add,map_ne_zero_iff _ k.injective]; positivity
  · rw [←map_add,←map_add,map_ne_zero_iff _ k.injective]; positivity
  · simpa only [map_mul,map_add,map_ofNat] using
      (map_ne_zero k).mpr (show 14*a+5*(b+c)≠0 by positivity)
  · simpa only [map_mul,map_add,map_ofNat] using
      (map_ne_zero k).mpr (show 14*c+5*(b+a)≠0 by positivity)

variable [IsAlgClosed K] {j : FieldOf K →+* E}

theorem linked (l : Charts i D s) (r : ListEq i D s (k a) (k b) (k c) X A F)
    (m : Param i s j) (v : avg F∈j.fieldRange) (g : Root a b c t) :
    ∃ (N : ℕ) (k h : ℤ), 0<N ∧ k < (N:ℤ) ∧ Balance a b c t N k (-(N:ℤ)) 0 h := by
  obtain ⟨w,U,V,_,e,_⟩ := LineIdentity.simultaneous r l (positive g.left g.middle g.right k) m v
  obtain ⟨q,p,h⟩ := strict l r e g
  exact integers p h

theorem excludes (l : Charts i D s) (r : ListEq i D s (k a) (k b) (k c) X A F)
    (m : Param i s j) (v : avg F∈j.fieldRange) (g : Root a b c t) :
    ¬Separate a b c t := by
  obtain ⟨_,_,_,_,h,e⟩ := linked l r m v g
  exact fun y => LineBalance.reject y e h

theorem dependent (l : Charts i D s) (r : ListEq i D s (k a) (k b) (k c) X A F)
    (m : Param i s j) (v : avg F∈j.fieldRange)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    ∃ t, Root a b c t ∧
      ∀ L : Subfield ℝ, a∈L → b∈L → c∈L → ¬Five L t := by
  obtain ⟨t,h⟩ := exists_positive ha hb hc
  exact ⟨t,h,fun _ h1 h2 h3 f => excludes l r m v h (h.separate h1 h2 h3 f)⟩

end
end Three.LineCentral
