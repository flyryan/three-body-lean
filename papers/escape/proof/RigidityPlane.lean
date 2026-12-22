import RigidityAffine

/-! Every infinitesimal displacement of zero relative angular momentum lies in the triangle plane. -/
namespace Three.Rigidity
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E} {D : E → E}
  {a b c d u v s t : E} {Q A U W : Idx → E} {f r j : Edge → E}
open Axial Ruler Sphere


lemma plane_of_spin (n : Ruler.x Q ×₃ Ruler.y Q≠0)
    (h : Sphere.spin m g Q W=0) :
    Sphere.Flat (Ruler.x Q ×₃ Ruler.y Q) W := by
  let N := Ruler.x Q ×₃ Ruler.y Q
  let X := N ⋆₃ Ruler.x W
  let Y := N ⋆₃ Ruler.y W
  have z := congrArg (fun v => N ×₃ v) h
  change N ×₃ (g (m.m₁*m.m₂) • _+g (m.m₂*m.m₃) • _+g (m.m₁*m.m₃) • _)=N ×₃ 0 at z
  have tx : N ⋆₃ Ruler.x Q=0 := cross_dot_l _ _
  have ty : N ⋆₃ Ruler.y Q=0 := cross_dot_r _ _
  rw [cross_sum,cross_sum,cross_scaled,cross_scaled,cross_scaled] at z
  simp only [double_cross,dot_add,tx,ty,zero_add,zero_smul,sub_zero,smul_smul,
    smul_add,cross_zero] at z
  rw [add_add_add_comm,←add_smul,←add_smul] at z
  rw [show (0 : V E)=(0:E) • Ruler.x Q+(0:E) • Ruler.y Q by simp] at z
  obtain ⟨i,j⟩ := read_row n z
  have u : g m.m₁≠0 := (map_ne_zero_iff g g.injective).mpr m.h₁.ne'
  have v : g m.m₂≠0 := (map_ne_zero_iff g g.injective).mpr m.h₂.ne'
  have w : g m.m₃≠0 := (map_ne_zero_iff g g.injective).mpr m.h₃.ne'
  have p : g m.m₂*X+g m.m₃*(X+Y)=0 := by
    apply mul_left_cancel₀ u
    simp only [map_mul] at i
    dsimp only [X,Y]
    linear_combination i
  have q : g m.m₂*Y+g m.m₁*(X+Y)=0 := by
    apply mul_left_cancel₀ w
    simp only [map_mul] at j
    dsimp only [X,Y]
    linear_combination j
  have r : X+Y=0 := by
    apply mul_left_cancel₀ ((map_ne_zero_iff g g.injective).mpr m.mass_pos.ne')
    rw [Data.mass,map_add,map_add]
    linear_combination p+q
  rw [r,mul_zero,add_zero] at p q
  exact ⟨(mul_eq_zero.mp p).resolve_left v,(mul_eq_zero.mp q).resolve_left v⟩

end
end Three.Rigidity
