import ImpulseGeometrySlice

/-! The three speed tests and the three transverse tests kill the chosen eight directions. -/
namespace Three.ImpulseGeometry
noncomputable section
open RealPhase Filter Topology
variable {q v w u a b : V ℝ} {x y : Point} {α β γ : ℝ}
variable {p : State} {i : Fin 8 → ℝ} {A : Point → Point} {e : Edge} {c : Edge → ℝ}

lemma speed_zero (h : edgeAt x .x ×₃ edgeAt x .y ≠ 0)
    (s : ∀ e, edgeAt x e ⋆₃ edgeAt (slice x i).2 e = 0) :
    (slice x i).2=0 ∧ i 5=0 ∧ i 6=0 ∧ i 7=0 := by
  have hx := s .x
  rw [vel_x,dot_mul] at hx
  have j := (mul_eq_zero.mp hx).resolve_right (self_ne (velocity_edges h _))
  have b : edgeAt (slice x i).2 .x=0 := by rw [vel_x,j,zero_smul]
  have f := s .z
  rw [at_z,at_z,b,zero_add,add_dot,s .y,add_zero] at f
  have g : edgeAt (slice x i).2 .y = 0 := by
    by_contra t
    apply self_ne t
    nth_rw 1 [vel_y]
    rw [add_dot,mul_dot,mul_dot,f,s .y,mul_zero,mul_zero,zero_add]
  exact ⟨from_edges b g,j,independent h ((vel_y x i).symm.trans g)⟩

lemma position_zero (h : edgeAt x .x ×₃ edgeAt x .y ≠ 0)
    (s : ∀ e, ∃ r : ℝ, edgeAt (slice x i).1 e = r • edgeAt x e) :
    i 0=0 ∧ i 1=0 ∧ i 2=0 ∧ i 3=0 ∧ i 4=0 := by
  obtain ⟨a,ea⟩ := s .x
  obtain ⟨b,eb⟩ := s .y
  obtain ⟨c,ec⟩ := s .z
  rw [at_z,at_z,ea,eb,smul_add] at ec
  rw [pos_x] at ea
  have e := congrArg (fun t => (edgeAt x .x ×₃ edgeAt x .y) ⋆₃ t) ea
  simp only [dot_add,dot_mul,cross_dot_l,cross_dot_r,mul_zero,zero_add] at e
  have j := (mul_eq_zero.mp e).resolve_right (self_ne h)
  rw [j,zero_smul,add_zero] at ea
  have k := independent h (α:=-a) (β:=i 0) (by rw [ea,neg_smul,neg_add_cancel])
  have z := neg_eq_zero.mp k.1
  rw [z,zero_smul,zero_add] at ec
  have n := independent h (α:=c) (β:=c-b) (by
    rw [sub_smul,← add_sub_assoc,← ec,sub_self])
  rw [(sub_eq_zero.mp n.2).symm,n.1,zero_smul] at eb
  exact ⟨k.2,j,pos_y eb⟩

end
end Three.ImpulseGeometry
