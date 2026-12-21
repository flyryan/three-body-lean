module

public import LineSign.Below

@[expose] public section
namespace LineSign.Pencil

variable {U V x : ℝ}

theorem right (b : Gates.tip.Contains U V) (hv : 1<V) (h : 26≤atPoint U V shift*x) :
    cubic U V x<0 := by
  let d:=atPoint U V shift
  let y:=d*x-26
  have yl : 0≤y:=sub_nonneg.mpr h
  have hd : 0<d:=by
    simp only [d,shift,Read.sub,Read.mul,Read.number,Read.second]
    norm_num
    linarith
  have s0:=Read.pos tip_c0s b
  have s1:=Read.pos tip_c1s b
  have s2:=Read.pos tip_c2s b
  have s3:=Read.pos tip_c3s b
  have t : 0<atPoint U V c0s + atPoint U V c1s*y +
      atPoint U V c2s*y^2 + atPoint U V c3s*y^3:=by positivity
  have eq : d^3*(-cubic U V x)=
      atPoint U V c0s + atPoint U V c1s*y +
      atPoint U V c2s*y^2 + atPoint U V c3s*y^3 := by
    simp only [c0s,c1s,c2s,c3s,cubic,y,d,Read.neg,Read.add,Read.mul,Read.pow,Read.number]
    norm_num
    ring
  rw [←eq] at t
  exact neg_pos.mp (pos_of_mul_pos_right t (by positivity))

end LineSign.Pencil
