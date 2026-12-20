import ContactRowsFinal
import ContactFlowEighth

/-! Nineteen differential consequences of four scalar constraints. -/
namespace Three.ContactFlow
noncomputable section
open Three.ContactRows _root_.Three.ContactCode _root_.Three.ContactCode.Frame
variable {K : Type} [Field K] [CharZero K] {x C s A b h : K} {D : K → K}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

variable {X Y : K → K}

omit [CharZero K] in
theorem all_equations (d : RulesX x C s A b h X) (e : RulesY x C s A b h Y)
    (eP : fP x C s A b h=0) (eQ : fQ x C s A b h=0)
    (eR : fR x C s A b h=0) (eS : fS x C s A b h=0) :
    Equations x C s A b h := by
  have eXP := nextXP d eP
  have eXR := nextXR d eR
  have eXS := nextXS d eS
  have eYP := nextYP e eP
  have eYR := nextYR e eR
  have eYS := nextYS e eS
  have eXXP := nextXXP d eXP
  have eXXR := nextXXR d eXR
  have eXXS := nextXXS d eXS
  have eXYR := nextXYR d eYR
  have eXYS := nextXYS d eYS
  have eYXP := nextYXP e eXP
  have eYXR := nextYXR e eXR
  have eYXS := nextYXS e eXS
  have eYYP := nextYYP e eYP
  have eYYR := nextYYR e eYR
  have eYYS := nextYYS e eYS
  have eXXXP := nextXXXP d eXXP
  have eYXXP := nextYXXP e eXXP
  exact ⟨eP,eQ,eR,eS,eXP,eXR,eXS,eYP,eYR,eYS,eXXP,eXXR,eXXS,
    eXYR,eXYS,eYXP,eYXR,eYXS,eYYP,eYYR,eYYS,eXXXP,eYXXP⟩

theorem relation (d : RulesX x C s A b h X) (e : RulesY x C s A b h Y)
    (eP : fP x C s A b h=0) (eQ : fQ x C s A b h=0)
    (eR : fR x C s A b h=0) (eS : fS x C s A b h=0)
    (nx : x≠0) (nr : x+1≠0) (ns : s≠0) : s*A=(x+1)*(C*b) := by
  have ny : Y x≠0 := by
    have j : Y x= -8*s*x*(x+1) := by
      rw [e.dx]
      simp only [evalAt]
      ring
    rw [j]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ns) nx) nr
  exact ContactRows.relation e.law ny (all_equations d e eP eQ eR eS)

omit [CharZero K] in
theorem product_zero (d : RulesX x C s A b h X) (e : RulesY x C s A b h Y)
    (j : s*A=(x+1)*(C*b)) :
    12*b^2*x*(x+1)^2*(C^2*(x+1)+s^2)=0 := by
  have p := congrArg X j
  have q := congrArg Y j
  simp only [prodD d.law, d.law.add,d.law.one,d.ds,d.dA,d.dx,d.dC,d.db,evalAt] at p
  simp only [prodD e.law, e.law.add,e.law.one,e.ds,e.dA,e.dx,e.dC,e.db,evalAt] at q
  linear_combination s^2*q - C*s*p -
    2*(2*A*s*x^2 + 2*A*s*x - 5*C^2*s*x^2 - 3*C^2*s*x + 2*C^2*s +
      6*C*b*x^3 + 12*C*b*x^2 + 6*C*b*x + 5*s^3*x + 2*s^3 + 2*s*x^2 + 2*s*x)*j

omit [CharZero K] in
theorem rigid [LinearOrder K] [IsStrictOrderedRing K]
    (d : RulesX x C s A b h X) (e : RulesY x C s A b h Y)
    (eP : fP x C s A b h=0) (eQ : fQ x C s A b h=0)
    (eR : fR x C s A b h=0) (eS : fS x C s A b h=0)
    (px : 0<x) (ns : s≠0) : A=0 ∧ b=0 ∧ h=0 := by
  have pr : 0<x+1 := by positivity
  have j := relation d e eP eQ eR eS px.ne' pr.ne' ns
  have ez : b=0 := by
    by_contra nb
    have r : 0< C^2*(x+1)+s^2 :=
      add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg C) pr.le) (sq_pos_of_ne_zero ns)
    have m : 0< 12*b^2*x*(x+1)^2*(C^2*(x+1)+s^2) := by positivity
    exact m.ne' (product_zero d e j)
  have a : A=0 := by
    rw [ez,mul_zero,mul_zero] at j
    exact (mul_eq_zero.mp j).resolve_left ns
  refine ⟨a,ez,?_⟩
  have t := d.dA
  rw [a,d.law.zero,ez] at t
  simp only [evalAt] at t
  apply mul_left_cancel₀ (show 4*(x+1)≠0 by positivity)
  linear_combination -t

end
end Three.ContactFlow
