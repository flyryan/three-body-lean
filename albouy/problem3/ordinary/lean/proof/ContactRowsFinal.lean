import ContactRowsSeventh

/-! The scalar consequence of the frame equations. -/
namespace Three.ContactRows
noncomputable section
open _root_.Three.ContactCode _root_.Three.ContactCode.Frame
variable {K : Type} [Field K] [CharZero K] {x C s A b h : K} {D : K → K}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

structure Equations (x C s A b h : K) : Prop where
  eP : fP x C s A b h=0
  eQ : fQ x C s A b h=0
  eR : fR x C s A b h=0
  eS : fS x C s A b h=0
  eXP : fXP x C s A b h=0
  eXR : fXR x C s A b h=0
  eXS : fXS x C s A b h=0
  eYP : fYP x C s A b h=0
  eYR : fYR x C s A b h=0
  eYS : fYS x C s A b h=0
  eXXP : fXXP x C s A b h=0
  eXXR : fXXR x C s A b h=0
  eXXS : fXXS x C s A b h=0
  eXYR : fXYR x C s A b h=0
  eXYS : fXYS x C s A b h=0
  eYXP : fYXP x C s A b h=0
  eYXR : fYXR x C s A b h=0
  eYXS : fYXS x C s A b h=0
  eYYP : fYYP x C s A b h=0
  eYYR : fYYR x C s A b h=0
  eYYS : fYYS x C s A b h=0
  eXXXP : fXXXP x C s A b h=0
  eYXXP : fYXXP x C s A b h=0

omit [CharZero K] in
theorem rows (q : Equations x C s A b h) :
    ContactCode.valid x (mon C s A b h) 82 equations := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,trivial⟩
  · rw [row1,q.eP,mul_zero]
  · rw [row2,q.eR,mul_zero]
  · rw [row3,q.eP,mul_zero]
  · rw [row4,q.eQ,mul_zero]
  · rw [row5,q.eXP,mul_zero]
  · rw [row6,q.eS,mul_zero]
  · rw [row7,q.eP,mul_zero]
  · rw [row8,q.eYP,mul_zero]
  · rw [row9,q.eP,mul_zero]
  · rw [row10,q.eQ,mul_zero]
  · rw [row11,q.eXR,mul_zero]
  · rw [row12,q.eYS,mul_zero]
  · rw [row13,q.eXXP,mul_zero]
  · rw [row14,q.eYYP,mul_zero]
  · rw [row15,q.eR,mul_zero]
  · rw [row16,q.eP,mul_zero]
  · rw [row17,q.eQ,mul_zero]
  · rw [row18,q.eXP,mul_zero]
  · rw [row19,q.eS,mul_zero]
  · rw [row20,q.eP,mul_zero]
  · rw [row21,q.eYP,mul_zero]
  · rw [row22,q.eP,mul_zero]
  · rw [row23,q.eQ,mul_zero]
  · rw [row24,q.eXR,mul_zero]
  · rw [row25,q.eYS,mul_zero]
  · rw [row26,q.eXXP,mul_zero]
  · rw [row27,q.eYYP,mul_zero]
  · rw [row28,q.eR,mul_zero]
  · rw [row29,q.eQ,mul_zero]
  · rw [row30,q.eXP,mul_zero]
  · rw [row31,q.eQ,mul_zero]
  · rw [row32,q.eP,mul_zero]
  · rw [row33,q.eYR,mul_zero]
  · rw [row34,q.eXS,mul_zero]
  · rw [row35,q.eYXP,mul_zero]
  · rw [row36,q.eR,mul_zero]
  · rw [row37,q.eXP,mul_zero]
  · rw [row38,q.eS,mul_zero]
  · rw [row39,q.eYP,mul_zero]
  · rw [row40,q.eP,mul_zero]
  · rw [row41,q.eXXR,mul_zero]
  · rw [row42,q.eYYR,mul_zero]
  · rw [row43,q.eYXS,mul_zero]
  · rw [row44,q.eXYS,mul_zero]
  · rw [row45,q.eXXXP,mul_zero]
  · rw [row46,q.eS,mul_zero]
  · rw [row47,q.eP,mul_zero]
  · rw [row48,q.eYP,mul_zero]
  · rw [row49,q.eP,mul_zero]
  · rw [row50,q.eQ,mul_zero]
  · rw [row51,q.eXR,mul_zero]
  · rw [row52,q.eYS,mul_zero]
  · rw [row53,q.eXXP,mul_zero]
  · rw [row54,q.eYYP,mul_zero]
  · rw [row55,q.eS,mul_zero]
  · rw [row56,q.eYP,mul_zero]
  · rw [row57,q.eR,mul_zero]
  · rw [row58,q.eXP,mul_zero]
  · rw [row59,q.eQ,mul_zero]
  · rw [row60,q.eYXR,mul_zero]
  · rw [row61,q.eXYR,mul_zero]
  · rw [row62,q.eXXS,mul_zero]
  · rw [row63,q.eYYS,mul_zero]
  · rw [row64,q.eYXXP,mul_zero]
  · rw [row65,q.eP,mul_zero]
  · rw [row66,q.eQ,mul_zero]
  · rw [row67,q.eXR,mul_zero]
  · rw [row68,q.eYS,mul_zero]
  · rw [row69,q.eXXP,mul_zero]
  · rw [row70,q.eYYP,mul_zero]
  · rw [row71,q.eP,mul_zero]
  · rw [row72,q.eYR,mul_zero]

theorem relation (d : Law D) (n : D x≠0) (q : Equations x C s A b h) :
    s*A=(x+1)*(C*b) := by
  have w := ContactCode.identity d n (rows q)
  exact w

end
end Three.ContactRows
