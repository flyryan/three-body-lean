import RigidityPull

/-! A triangle determines all three scalar pair-force coefficients from the relative acceleration. -/
namespace Three.Rigidity
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E} {D : E → E}
  {a b c d u v s t : E} {Q A U W : Idx → E} {f r j : Edge → E}
open Axial Ruler Sphere


lemma read_row {X Y : V E} (n : X ×₃ Y≠0)
    (h : a • X+b • Y=c • X+d • Y) : a=c ∧ b=d := by
  have k := congrArg (fun v => v ×₃ Y) h
  have l := congrArg (fun v => X ×₃ v) h
  simp only [sum_cross,scaled_cross,cross_self,smul_zero,add_zero] at k
  simp only [cross_sum,cross_scaled,cross_self,smul_zero,zero_add] at l
  exact ⟨sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul,k,sub_self] :
    (a-c) • (X ×₃ Y)=0)).resolve_right n),
    sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul,l,sub_self] :
    (b-d) • (X ×₃ Y)=0)).resolve_right n)⟩

lemma recover (n : Ruler.x Q ×₃ Ruler.y Q≠0)
    (h : pull m g f Q=pull m g j Q) : f=j := by
  have l : aa m g f=aa m g j ∧ ab m g f=ab m g j :=
    read_row n (congrArg Ruler.x h)
  have k : ba m g f=ba m g j ∧ bb m g f=bb m g j :=
    read_row n (congrArg Ruler.y h)
  have dx := mul_left_cancel₀ ((map_ne_zero_iff g g.injective).mpr m.h₁.ne') k.1
  have dy := mul_left_cancel₀ ((map_ne_zero_iff g g.injective).mpr m.h₃.ne') l.2
  have dz : f .z=j .z := by
    apply mul_left_cancel₀ ((map_ne_zero_iff g g.injective).mpr m.mass_pos.ne')
    rw [Data.mass,map_add,map_add]
    have eq := l.1
    unfold aa at eq
    linear_combination -eq-(g m.m₁+g m.m₂)*dx
  funext i
  cases i
  · linear_combination dx+dz
  · linear_combination dy+dz
  exact dz

end
end Three.Rigidity
