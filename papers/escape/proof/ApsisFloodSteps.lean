import ApsisFloodRings

/-! Every sufficiently short vector in the plane is the sum of two unit headings. -/
namespace Three.ApsisFlood
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler ApsisEnergy Filter Topology ApsisSheet ApsisView ApsisPort ApsisImage PhasePath
variable {m : Data} {t h k R a d u : ℝ} {I : Set ℝ} {p v : ℝ→Triple} {s : ℝ}
  {ℓ H A B X Y U W N L : V ℝ} {r b : Snapshot} {S T : Set Snapshot} {E : Set (V ℝ)}


lemma perpendicular_to (l : H≠0) (o : H ⋆₃ X=0) :
    ∃ W,ApsisSheet.unit H W ∧ W ⋆₃ X=0 := by
  by_cases h : X=0
  · obtain ⟨W,u,g⟩:=PhaseOrbitBase.unit_perp H
    exact ⟨W,⟨u,g⟩,h.symm ▸ dot_zero W⟩
  have n : H ×₃ X≠0:=by
    intro v
    have r:=cross_sq H X
    rw [v,zero_dot,o,zero_pow (by decide),sub_zero] at r
    exact (mul_pos (Umbilic.pos l) (Umbilic.pos h)).ne r
  refine ⟨_,(norm_dir n ((dot_comm _ _).trans (cross_dot_l _ _))).1,?_⟩
  rw [ApsisSheet.ray,mul_dot,cross_dot_r,mul_zero]

lemma steps (l : H≠0) (o : H ⋆₃ X=0) (w : X ⋆₃ X≤1) :
    ∃ N L,ApsisSheet.unit H N ∧ ApsisSheet.unit H L ∧ N+L=(2:ℝ) • X := by
  obtain ⟨W,u,v⟩:=perpendicular_to l o
  let r:=Real.sqrt (1-X ⋆₃ X)
  have h:r^2=1-X ⋆₃ X:=Real.sq_sqrt (sub_nonneg.mpr w)
  have m : ∀ s:ℝ,s^2=r^2→ApsisSheet.unit H (X+s • W) := by
    intro s b
    constructor
    · rw [add_dot,dot_add,dot_add,dot_mul,mul_dot,mul_dot,dot_mul,u.1,v,dot_comm X W,v]
      nlinarith
    rw [dot_add,o,dot_mul,u.2,mul_zero,add_zero]
  refine ⟨_,_,m r rfl,m (-r) (neg_sq _),?_⟩
  rw [neg_smul,two_smul,add_add_add_comm,add_neg_cancel,add_zero]

end
end Three.ApsisFlood
