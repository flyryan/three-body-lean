import ExitColumnLinear

/-! A normal cross product carries every transverse output to the velocity direction. -/
namespace Three.ExitColumn
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve 
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ} {x y z : V ℝ}


def twist (v : Point) : Push where
  toFun Y:=pack (edgeAt Y .x ×₃ pole v) (edgeAt Y .y ×₃ pole v)
  map_add' Y Z:=by
    rw [PathForce.edge_add,PathForce.edge_add,sum_cross,sum_cross]
    funext t
    cases t <;> rfl
  map_smul' a Y:=by
    rw [PathForce.edge_smul,PathForce.edge_smul,scaled_cross,scaled_cross]
    funext t
    cases t <;> rfl

lemma twist_act (m : Data) (v : Point) (g : ℝ) (i : Edge) (x : V ℝ) :
    twist v (act m v g i x)=act m v g i (x ×₃ pole v) := by
  change pack _ _ = _
  rw [edge,edge,scaled_cross,scaled_cross]
  funext t
  cases t <;> simp only [pack,Sum.elim_inl,Sum.elim_inr,coupling,Pi.smul_apply,
    smul_eq_mul,act,LinearMap.coe_mk,AddHom.coe_mk,PathForce.coeff,PathForce.axis,id_eq] <;> ring

lemma dot_pole (v : Point) (i : Edge) : edgeAt v i ⋆₃ pole v=0 := by
  rw [dot_comm]
  cases i
  · exact cross_dot_l _ _
  · exact cross_dot_r _ _
  rw [at_z,dot_add,pole,cross_dot_l,cross_dot_r,add_zero]

def fraction (v : Point) (i : Edge) (x : V ℝ) :=
  (edgeAt v i ⋆₃ (x ×₃ pole v))/speed v i

lemma parallel (h : Scalene v) (p : edgeAt v i ⋆₃ x=0) :
    x ×₃ pole v=fraction v i x • edgeAt v i := by
  have e : edgeAt v i ×₃ (x ×₃ pole v)=0 := by
    rw [double_cross,dot_pole,p,zero_smul,zero_smul,sub_zero]
  have b:=double_cross (edgeAt v i) (edgeAt v i) (x ×₃ pole v)
  rw [e,cross_zero,eq_comm,sub_eq_zero] at b
  rw [fraction,div_eq_inv_mul,mul_smul,b]
  exact (inv_smul_smul₀ (h.positive i).ne' _).symm

end
end Three.ExitColumn
