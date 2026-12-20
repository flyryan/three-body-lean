import LinePlacesRange

/-! All finite directions and infinity occur on a single finite extension. -/
namespace Three.LinePlaces
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {s z : E} {D : E → E} {i : K →+* E} {j h : FieldOf K →+* E}


omit [CharZero E] in
theorem variable_map (l : Law D) (d : D s=1) (f : ∀ c, D (i c)=0) :
    ∃ j : FieldOf K →+* E, Param i s j := by
  have h : ¬AlgebraicOver i s := fun a => one_ne_zero (d.symm.trans (a.fixed l f))
  obtain ⟨j,b,v⟩ := LineChart.embed h
  exact ⟨j,b,v⟩

theorem charts [IsAlgClosed K] (m : Param i s j) (u : FiniteDimensional j.fieldRange E)
    (l : Law D) (d : D s=1) (f : ∀ c, D (i c)=0) : Charts i D s := by
  have y : s∈j.fieldRange := ⟨_,m.var⟩
  refine ⟨l,f,d,fun b => ?_,?_⟩
  · have ds : D (s-i b)=1 := by rw [l.sub,d,f,sub_zero]
    obtain ⟨h,g⟩ := variable_map l ds f
    have q : s∈h.fieldRange := by
      have v : s-i b∈h.fieldRange := ⟨_,g.var⟩
      simpa only [sub_add_cancel] using h.fieldRange.add_mem v (show i b ∈ h.fieldRange from ⟨_,g.base b⟩)
    have a := same m g q (j.fieldRange.sub_mem y ⟨_,m.base b⟩)
    rw [a] at u
    exact origin g u l ds f
  have n : s≠0 := fun e => one_ne_zero (d.symm.trans (by rw [e,l.zero]))
  have r := reverse_law l s
  have t := reverse_step l d n
  have b : ∀ c, reverseD D s (i c)=0 := fun c => by rw [reverseD,f,mul_zero]
  obtain ⟨h,g⟩ := variable_map r t b
  have q : s∈h.fieldRange := by
    have v : s⁻¹∈h.fieldRange := ⟨_,g.var⟩
    simpa only [inv_inv] using h.fieldRange.inv_mem v
  have a := same m g q (j.fieldRange.inv_mem y)
  rw [a] at u
  exact origin g u r t b

end
end Three.LinePlaces
