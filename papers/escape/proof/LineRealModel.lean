import LineConstantsFinal

/-! Real mass-normalized variables in a fixed order on a line -/
namespace Three.LineReal
noncomputable section
open ZPlane LineChart LineKinetic LineConstants LineNormals ComplexConjugate
variable {E L : Type*} [Field E] [Field L] {c : ℝ →+* E} {e : E →+* L} {j : ℂ →+* L} {a w : ℂ} {h r s t : ℝ} {x y u v : E} {F : E → E} {D : L → L}


def gap (c : ℝ →+* E) (x y : E) (a : ℂ) := c a.re*x + c a.im*y
def pot (c : ℝ →+* E) (x y : E) (a : ℂ) (r : ℝ) := c r / gap c x y a
def ax (c : ℝ →+* E) (x y : E) (a : ℂ) (r : ℝ) := -(c a.re * c r / gap c x y a ^ 2)
def ay (c : ℝ →+* E) (x y : E) (a : ℂ) (r : ℝ) := -(c a.im * c r / gap c x y a ^ 2)

structure System (c : ℝ →+* E) (x y u v : E) (F : E → E) (h : ℝ) (a w : ℂ)
    (r s t : ℝ) : Prop where
  law : Law F
  fixed : ∀ z, F (c z) = 0
  xdot : F x = u
  ydot : F y = v
  energy : u^2 + v^2 = 2*(c h + pot c x y a r + pot c x y w s + pot c x y (a+w) t)
  udot : F u = ax c x y a r + ax c x y w s + ax c x y (a+w) t
  vdot : F v = ay c x y a r + ay c x y w s + ay c x y (a+w) t
  nz : gap c x y a ≠ 0 ∧ gap c x y w ≠ 0 ∧ gap c x y (a+w) ≠ 0

def up (e : E →+* L) (j : ℂ →+* L) (x y : E) := e x + j Complex.I * e y
def down (e : E →+* L) (j : ℂ →+* L) (x y : E) := e x - j Complex.I * e y

structure Place (c : ℝ →+* E) (e : E →+* L) (j : ℂ →+* L) : Prop where
  real : ∀ z : ℝ, j z = e (c z)

lemma isq (j : ℂ →+* L) : j Complex.I ^ 2 = -1 := by
  rw [pow_two,←map_mul,Complex.I_mul_I,map_neg,map_one]

lemma Place.coord (b : Place c e j) (a : ℂ) :
    j a = up e j (c a.re) (c a.im) := by
  calc
    j a = j (↑a.re + ↑a.im * Complex.I) := congrArg j a.re_add_im.symm
    _ = _ := by rw [map_add,map_mul,b.real,b.real,mul_comm (e _),up]

lemma Place.conjugate (b : Place c e j) (a : ℂ) :
    j (conj a) = down e j (c a.re) (c a.im) := by
  rw [b.coord,up,Complex.conj_re,Complex.conj_im,map_neg,map_neg,mul_neg,←sub_eq_add_neg,down]

end
end Three.LineReal
