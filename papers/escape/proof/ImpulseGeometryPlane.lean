import ImpulseGeometryRead

/-! Positive height leaves two independent transverse measurements at fixed velocity. -/
namespace Three.ImpulseGeometry
noncomputable section
open RealPhase Filter Topology
variable {q v w u a b : V ℝ} {x y : Point} {α β γ : ℝ}

lemma velocity_edges {z : Point} (h : edgeAt z .x ×₃ edgeAt z .y ≠ 0)
    (e : Edge) : edgeAt z e ≠ 0 := by
  intro h0
  apply h
  cases e with
  | x => rw [h0,zero_cross]
  | y => rw [h0,cross_zero]
  | z =>
    rw [at_z] at h0
    have t := congrArg (fun u => edgeAt z .x ×₃ u) h0
    simpa only [cross_sum,cross_self,zero_add,cross_zero] using t

lemma high {s : State} {A : Point → Point} {e : Edge} (h : 0 < height A e s) :
    D A e s ⋆₃ D A e s ≠ 0 ∧ B e s ×₃ D A e s ≠ 0 := by
  unfold height shift at h
  have j : D A e s ⋆₃ D A e s ≠ 0 := by
    intro l
    simp [l] at h
  refine ⟨j,fun n => h.ne ?_⟩
  have r := cross_sq (B e s) (D A e s)
  rw [n,zero_dot] at r
  field_simp
  linear_combination r

lemma basis (hv : v≠0) (t : q ×₃ w ≠ 0) (h : v ⋆₃ q = 0) (k : v ⋆₃ w = 0) :
    (q ×₃ w) ⋆₃ v ≠ 0 := by
  have z : v ×₃ (q ×₃ w) = 0 := by
    rw [double_cross,h,k,zero_smul,zero_smul,sub_zero]
  intro e
  have r := cross_sq v (q ×₃ w)
  rw [z,zero_dot,dot_comm v (q ×₃ w),e,zero_pow (by decide),sub_zero] at r
  exact mul_ne_zero (self_ne hv) (self_ne t) r.symm

lemma detect {s : State} {A : Point → Point} {e : Edge}
    (v0 : edgeAt s.2 e ≠ 0) (h : 0 < height A e s)
    (d : normal (edgeAt s.2 e) u ⋆₃ D A e s = 0)
    (b : normal (edgeAt s.2 e) u ⋆₃ B e s = 0) :
    ∃ l : ℝ, u = l • edgeAt s.2 e := by
  have t := basis v0 (high h).2 (transverse v0 _) (transverse v0 _)
  have r := perp_zero t ((dot_comm _ _).trans b) ((dot_comm _ _).trans d)
    (transverse v0 u)
  exact ⟨_,sub_eq_zero.mp r⟩

end
end Three.ImpulseGeometry
