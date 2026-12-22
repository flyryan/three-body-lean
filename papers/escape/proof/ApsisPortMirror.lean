import ApsisPortBasic

/-! A rational chord of directions through any two headings, including opposite endpoints. -/
namespace Three.ApsisPort
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler ApsisEnergy Filter Topology ApsisSheet ApsisView PhasePath
variable {m : Data} {t h k R a d u : ℝ} {I : Set ℝ} {p v : ℝ→Triple} {s : ℝ}
  {ℓ H A B X Y U W N L : V ℝ} {r b : Snapshot} {S T : Set Snapshot} {X₁ X₂ : ℝ→V ℝ} {g : ℝ→ℝ}


def mirror (X W : V ℝ) := X-(2*(X ⋆₃ W)/(W ⋆₃ W)) • W

lemma unit_mirror (u : ApsisSheet.unit H X) (z : H ⋆₃ W=0) :
    ApsisSheet.unit H (mirror X W) := by
  constructor
  · by_cases v : W ⋆₃ W=0
    · simpa only [mirror,v,div_zero,zero_smul,sub_zero] using u.1
    rw [mirror,sub_dot,dot_sub,dot_sub,mul_dot,mul_dot,dot_mul,dot_mul,
      dot_comm W X,u.1]
    field_simp
    ring
  rw [mirror,dot_sub,u.2,dot_mul,z,mul_zero,sub_zero]

lemma connect (l : H≠0) (u : ApsisSheet.unit H X) (v : ApsisSheet.unit H Y) :
    ∃ P:ℝ→V ℝ,triple P ∧ P 0=X ∧ P 1=Y ∧ ∀ s,ApsisSheet.unit H (P s) := by
  by_cases xy : X=Y
  · exact ⟨_,const X,rfl,xy,fun _=>u⟩
  let D:=H ×₃ X
  let E:=X-Y
  let W:ℝ→V ℝ:=fun s=>D+s • (E-D)
  have w0 : W 0=D:=by simp [W]
  have w1 : W 1=E:=by simp [W]
  have f : E ⋆₃ E≠0:=(Umbilic.pos (sub_ne_zero.mpr xy)).ne'
  have e : D ⋆₃ D≠0:=by
    rw [show D=H ×₃ X by rfl,cross_sq,u.1,u.2]
    simpa using (Umbilic.pos l).ne'
  refine ⟨fun s=>mirror X (W s),?_,?_,?_,?_⟩
  · have w : triple W:=(const D).add ((const (E-D)).scale Regular.id)
    exact (const X).sub (w.scale (((Regular.const 2).mul ((const X).dot w)).div
      (w.dot w) (by simpa only [w0] using e) (by simpa only [w1] using f)))
  · change mirror X (W 0)=X
    rw [w0,mirror,show X ⋆₃ D=0 from (dot_comm _ _).trans (cross_dot_r _ _)]
    simp
  · have a : 2*(X ⋆₃ E)=E ⋆₃ E:=by
      unfold E
      rw [sub_dot,dot_sub,dot_sub,dot_comm Y X,u.1,v.1]
      ring
    change mirror X (W 1)=Y
    rw [w1,mirror,a,div_self f,one_smul]
    exact sub_sub_cancel _ _
  intro s
  apply unit_mirror u
  have q : H ⋆₃ D=0:=(dot_comm _ _).trans (cross_dot_l _ _)
  rw [show W s=D+s • (E-D) by rfl,dot_add,dot_mul,dot_sub,q,
    show H ⋆₃ E=0 by rw [show E=X-Y by rfl,dot_sub,u.2,v.2,sub_zero]]
  ring

end
end Three.ApsisPort
