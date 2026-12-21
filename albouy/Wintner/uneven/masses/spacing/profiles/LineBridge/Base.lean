module

public import LineBridge.Inversion
public import LineGuard.Extract

@[expose] public section
noncomputable section
namespace LineBridge
open scoped Matrix Classical

open Four LinePencil LineSign
open LineSign.Pencil (atPoint)
variable {U V : ℝ}

open LineJet

lemma X_col : column U V (X U V)=triple 1 0 0 := by
  funext i
  cases i <;>
    simp only [column,triple,X,LineBridge.shift,defect,measure,W,LineMoment.weights,
      Matrix.cons_val] <;> ring

lemma Site.T_col (g : Site U V) : column U V (T U V)=triple 0 1 0 := by
  funext i
  cases i
  · simp [column,triple,LineBridge.shift,T,Y]
  · simpa only [column,triple,defect,T,Y,tip,Matrix.cons_val,mul_zero,sub_zero,zero_add] using
      div_self g.tip_ne
  · simp only [column,triple,measure,T,Y,W,LineMoment.weights,Matrix.cons_val]
    ring

lemma Site.Z_col (g : Site U V) : column U V (Z U V)=triple 0 0 1 := by
  funext i
  cases i
  · simp [column,triple,LineBridge.shift,Z,endVec]
  · simp [column,triple,defect,Z,endVec]
  simp only [column,triple,Z,endVec,W,LineMoment.weights,measure,Matrix.cons_val,
    mul_zero,mul_one,zero_add]
  rw [mul_div_cancel₀ _ g.xp_ne,div_self g.depth_ne]

lemma volume_map (x y z : Label→ℝ) :
    volume (column U V x) (column U V y) (column U V z) =
    (xp U V/(tip U V*depth U V))*LineGuard.bracket x y z := by
  simp only [volume,column,triple,LineBridge.shift,defect,measure,W,LineMoment.weights,
    Matrix.cons_val,LineGuard.bracket_eq,mul_inv_rev,div_eq_mul_inv]
  ring

end LineBridge
