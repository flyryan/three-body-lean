module

public import Tilt.Vector

/-! A common expansion rule for the spatial and mass frames. -/
@[expose] public section
noncomputable section
namespace Tilt
open Matrix

variable {F : Type} [Field F]

theorem dual_rows (a b c x y z : V F)
    (ax : a ⬝ᵥ x = 1) (ay : a ⬝ᵥ y = 0) (az : a ⬝ᵥ z = 0)
    (bx : b ⬝ᵥ x = 0) (byy : b ⬝ᵥ y = 1) (bz : b ⬝ᵥ z = 0)
    (cx : c ⬝ᵥ x = 0) (cy : c ⬝ᵥ y = 0) (cz : c ⬝ᵥ z = 1) (t : V F) :
    t = (a ⬝ᵥ t) • x + (b ⬝ᵥ t) • y + (c ⬝ᵥ t) • z := by
  let A : Matrix Idx Idx F := of ![a,b,c]
  let B : Matrix Idx Idx F := (of ![x,y,z])ᵀ
  have ab : A * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact ax
    · exact ay
    · exact az
    · exact bx
    · exact byy
    · exact bz
    · exact cx
    · exact cy
    · exact cz
  have h : B *ᵥ A *ᵥ t = t := by rw [mulVec_mulVec,mul_eq_one_comm.mp ab,one_mulVec]
  ext j
  rw [← congrFun h j]
  change (fun i => B j i) ⬝ᵥ (A *ᵥ t) = _
  rw [vec3_dotProduct]
  change x j * (a ⬝ᵥ t) + y j * (b ⬝ᵥ t) + z j * (c ⬝ᵥ t) =
    (a ⬝ᵥ t)*x j + (b ⬝ᵥ t)*y j + (c ⬝ᵥ t)*z j
  ring

structure Ortho (e f n : V F) : Prop where
  en : e ⬝ᵥ e = 1
  fn : f ⬝ᵥ f = 1
  nn : n ⬝ᵥ n = 1
  ef : e ⬝ᵥ f = 0
  ne : n ⬝ᵥ e = 0
  nf : n ⬝ᵥ f = 0
  orient : n ⨯₃ e = f

namespace Ortho
variable {e f n : V F} (s : Ortho e f n)
include s

theorem fe : f ⬝ᵥ e = 0 := (dotProduct_comm f e).trans s.ef
theorem ez : e ⬝ᵥ n = 0 := (dotProduct_comm e n).trans s.ne
theorem fz : f ⬝ᵥ n = 0 := (dotProduct_comm f n).trans s.nf
theorem resolve (x : V F) : x = (x ⬝ᵥ e) • e + (x ⬝ᵥ f) • f + (x ⬝ᵥ n) • n := by
  rw [dotProduct_comm x e,dotProduct_comm x f,dotProduct_comm x n]
  exact dual_rows e f n e f n s.en s.ef s.ez s.fe s.fn s.fz s.ne s.nf s.nn x

theorem top : e ⨯₃ f = n := by
  rw [← s.orient,cross_cross_eq_smul_sub_smul',s.en,s.ne,one_smul,zero_smul,sub_zero]

theorem side : f ⨯₃ n = e := by
  rw [← s.orient,cross_cross_eq_smul_sub_smul,s.nn,s.ez,one_smul,zero_smul,sub_zero]

theorem triple (u v : V F) :
    n ⬝ᵥ (u ⨯₃ v) = (u ⬝ᵥ e)*(v ⬝ᵥ f) - (u ⬝ᵥ f)*(v ⬝ᵥ e) := by
  rw [← s.top,cross_dot_cross,dotProduct_comm e u,dotProduct_comm f v,
    dotProduct_comm e v,dotProduct_comm f u,mul_comm (v ⬝ᵥ e)]

theorem cycle : Ortho f n e := ⟨s.fn,s.nn,s.en,s.fz,s.ef,s.ez,s.top⟩

end Ortho
end Tilt
