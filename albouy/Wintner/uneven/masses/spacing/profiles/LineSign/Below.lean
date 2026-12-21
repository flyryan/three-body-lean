module

public import LineSign.View

@[expose] public section
namespace LineSign.Pencil

variable {U V x : ℝ}
noncomputable def quadratic (U V x : ℝ) :=
  atPoint U V quad0 + atPoint U V quad1*x + atPoint U V quad2*x^2
noncomputable def cubic (U V x : ℝ) :=
  atPoint U V cubic0 + atPoint U V cubic1*x +
  atPoint U V cubic2*x^2 + atPoint U V cubic3*x^3

theorem full (b : 0<atPoint U V quad0) (h : 0<atPoint U V barrier) (x : ℝ) :
    0<quadratic U V x := by
  by_cases ex : x=0
  · simpa [quadratic,ex] using b
  have t : 0<(2*atPoint U V quad0+atPoint U V quad1*x)^2+
      atPoint U V barrier*x^2 := by positivity
  have eq : 4*atPoint U V quad0*quadratic U V x=
      (2*atPoint U V quad0+atPoint U V quad1*x)^2+atPoint U V barrier*x^2 := by
    simp only [barrier,quadratic,Read.sub,Read.mul,Read.pow,Read.number]
    norm_num
    ring
  rw [←eq] at t
  exact pos_of_mul_pos_right t (by positivity)

theorem left (b : Gates.tip.Contains U V) (h : atPoint U V shift*x≤26) :
    0<quadratic U V x := by
  let d:=atPoint U V shift
  let y:=26-d*x
  have yl : 0≤y:=sub_nonneg.mpr h
  have s0:=Read.pos tip_q0s b
  have s1:=Read.pos tip_q1s b
  have s2:=Read.pos tip_quad2 b
  have t : 0<atPoint U V q0s + atPoint U V q1s*y + atPoint U V quad2*y^2:=by positivity
  have eq : d^2*quadratic U V x=
      atPoint U V q0s + atPoint U V q1s*y + atPoint U V quad2*y^2 := by
    simp only [q0s,q1s,quadratic,y,d,Read.neg,Read.add,Read.mul,Read.pow,Read.number]
    norm_num
    ring
  rw [←eq] at t
  exact pos_of_mul_pos_right t (sq_nonneg _)

end LineSign.Pencil
