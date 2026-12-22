import TraceRotation

/-! At a collinear instant and zero angular momentum, zero area
derivative forces radial motion. No assumption on the ratios of
the masses is required. -/
namespace Three.RealPhase.Data.Trace
noncomputable section
open Restriction
variable {m : Data} {n : V ℝ} {r : Snapshot} {h : ℝ}

lemma radial {x y p q : V ℝ} (a : x≠0) (b : x ×₃ y=0)
    (k : x ×₃ p+y ×₃ q=0)
    (d : ((α m) • p-(β m) • q) ×₃ y + x ×₃ ((γ m) • q-(β m) • p)=0) :
    x ×₃ p=0 ∧ x ×₃ q=0 := by
  obtain ⟨t,e⟩ := tilt_real a b
  have u : 0<α m*t^2+2*β m*t+γ m := by
    have v := inv_pos.mpr m.h₁
    have w := inv_pos.mpr m.h₂
    have z := inv_pos.mpr m.h₃
    unfold α β γ
    nlinarith [mul_nonneg v.le (_root_.sq_nonneg t),mul_nonneg w.le (_root_.sq_nonneg (t+1))]
  rw [e,scaled_cross] at k
  rw [e,cross_scaled,cross_flip _ x,cross_diff,cross_diff,cross_scaled,cross_scaled,
    cross_scaled,cross_scaled] at d
  have g : x ×₃ q=0 := by
    funext i
    have m₁ := congrFun k i
    have m₂ := congrFun d i
    apply mul_left_cancel₀ u.ne'
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,Pi.neg_apply,smul_eq_mul,
      Pi.zero_apply] at m₁ m₂ ⊢
    linear_combination m₂ + (α m * t + β m) * m₁
  rw [g,smul_zero,add_zero] at k
  exact ⟨k,g⟩

lemma line_state (k : r∈m.shell h 0) (z : area r=0)
    (d : observe (relative r) ∘ (m.derivative ∘ normalXY)=0)
    (b : n ⋆₃ (r.1.b-r.1.a)=0) : Frame.inPlane n r := by
  let φ := observe (relative r)
  have ang : φ ∘ m.L=0 := (read_angular k.1).trans k.2.2
  rw [L,map_addv,map_cross,map_cross] at ang
  have v := k.1
  have x : φ ∘ Xcol≠0 := (Tilt.read_pair v).1.trans_ne (sub_ne_zero.mpr v.1.1.symm)
  have y : (φ ∘ Xcol) ×₃ (φ ∘ Ycol)=0 := by rw [←map_cross];exact (read_area v).trans z
  rw [normalXY,dif_cross m.law,Xcol,Ycol,m.dpos,m.dpos,map_addv,map_cross,map_cross,
    m.ve_one,m.ve_two,map_subv,map_subv,smap,smap,smap,smap,c11,c12,c22,
    read_scalar v,read_scalar v,read_scalar v] at d
  obtain ⟨i,j⟩ := radial (m:=m) x y ang d
  have e : n ⋆₃ (φ ∘ Xcol)=0 := by rw [show φ ∘ Xcol=_ from (Tilt.read_pair v).1,b]
  have vanish {w : V ℝ} (q : (φ ∘ Xcol) ×₃ w=0) : n ⋆₃ w=0 := by
    obtain ⟨t,f⟩ := tilt_real x q
    rw [f,dot_mul,e,mul_zero]
  have u := vanish i
  have w := vanish j
  apply (Frame.plane_columns k.1).mpr
  intro l g
  rw [Frame.read_dot k.1]
  change n ⋆₃ (φ ∘ l)=0
  simp only [columns,Set.mem_insert_iff,Set.mem_singleton_iff] at g
  rcases g with rfl|rfl|rfl|rfl
  · exact e
  · exact vanish y
  · rw [m.ve_one,map_subv,smap,smap,dot_sub,dot_mul,dot_mul,u,w,mul_zero,mul_zero,sub_zero]
  · rw [m.ve_two,map_subv,smap,smap,dot_sub,dot_mul,dot_mul,u,w,mul_zero,mul_zero,sub_zero]

end
end Three.RealPhase.Data.Trace
