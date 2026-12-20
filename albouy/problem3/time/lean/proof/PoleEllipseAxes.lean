import PoleEllipseSeed

/-! The six scalar products of the eccentric-anomaly ellipse. -/
namespace Three.PoleEllipse
noncomputable section
open Filter Topology
namespace Seed
variable (p : Seed)


lemma AA : p.A ⋆₃ p.A = p.a^2-p.b^2 := by
  have hr := p.dist.ne'
  simp only [A,dot_sub,sub_dot,dot_mul,mul_dot,p.size,p.vis,dot_comm p.u p.x]
  unfold b
  field_simp
  ring

lemma BB : p.B ⋆₃ p.B = p.a^2-p.c^2 := by
  have hr := p.dist.ne'
  simp only [B,c,mul_dot,dot_mul,p.vis]
  field_simp
  ring

lemma pair : p.A ⋆₃ p.B = p.b*p.c := by
  have hr := p.dist.ne'
  simp only [A,B,c,sub_dot,mul_dot,dot_mul,p.vis]
  unfold b
  field_simp
  ring

lemma CA : p.C ⋆₃ p.A = p.a*p.c := by
  have hr := p.dist.ne'
  rw [C,sub_dot,p.AA,A,dot_sub,dot_mul,dot_mul,p.size]
  unfold b c
  field_simp
  ring

lemma CB : p.C ⋆₃ p.B = p.a*p.b := by
  rw [C,sub_dot,p.pair,B,dot_mul]
  unfold b c
  ring

lemma CC : p.C ⋆₃ p.C = p.c^2+p.b^2 := by
  have h : p.x = p.A + p.C := by simp [C]
  have q := p.size
  rw [show p.x ⋆₃ p.x = (p.A+p.C) ⋆₃ (p.A+p.C) from congrArg (fun x => x ⋆₃ x) h,
    add_dot,dot_add,dot_add,p.AA,dot_comm p.A p.C,p.CA] at q
  unfold c at *
  linarith

end Seed

end
end Three.PoleEllipse
