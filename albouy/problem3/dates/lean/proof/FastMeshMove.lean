import FastMeshTime

/-! A common translation law implies one constant affine increment. -/
namespace Three.FastMesh
noncomputable section
open Filter Topology RealPhase Set
variable {a b : ℝ} {S : Set ℝ}
variable {M : Submodule ℝ (ℝ → ℝ)}


/-- Simultaneous translation preserves the difference of two quotient values. -/
def Together (a b d : ℝ) (f g : ℝ → ℝ) :=
  ∀ t ∈ Ioo a b, t + d ∈ Ioo a b → ∀ u ∈ Ioo a b, u + d ∈ Ioo a b →
    (f (t+d)*g (u+d) - f (u+d)*g (t+d)) * (g t*g u) =
      (f t*g u-f u*g t)*(g (t+d)*g (u+d))

theorem Active.both {d : ℝ} {g : ℝ → ℝ} (u : Active a b g)
    (c : ContinuousOn g (Ioo a b)) (h : 0 < d) (l : d < b-a) :
    ∃ t ∈ Ioo a b, t+d ∈ Ioo a b ∧ g t ≠ 0 ∧ g (t+d) ≠ 0 := by
  have x : a < b-d := by linarith
  obtain ⟨r,i,j⟩ := exists_between x
  have rr : r ∈ Ioo a b := ⟨i,by linarith⟩
  obtain ⟨s,gs,i',j'⟩ := ((u r rr).and_eventually (isOpen_Ioo.eventually_mem
      (show r ∈ Ioo a (b-d) from ⟨i,j⟩))).exists
  have ss : s ∈ Ioo a b := ⟨i',by linarith⟩
  have sk : s+d ∈ Ioo a b := ⟨by linarith,by linarith⟩
  have ct : Tendsto (fun z => z-d) (𝓝 (s+d)) (𝓝 s) := by
    simpa using (show Tendsto (fun z : ℝ => z) (𝓝 (s+d)) (𝓝 (s+d)) from tendsto_id).sub_const d
  have e := (isOpen_Ioo.eventually_mem ss).and
    ((c.continuousAt (isOpen_Ioo.mem_nhds ss)).eventually_ne gs)
  obtain ⟨z,gz,k,rk,ne⟩ :=
    ((u _ sk).and_eventually ((isOpen_Ioo.eventually_mem sk).and (ct.eventually e))).exists
  exact ⟨z-d,rk,by simpa using k,ne,by simpa using gz⟩

theorem Together.affine {d : ℝ} {f g : ℝ → ℝ} (j : Together a b d f g)
    (u : Active a b g) (c : ContinuousOn g (Ioo a b)) (h : 0 < d) (l : d < b-a) :
    ∃ w : ℝ, Step a b d (fun t => f t - w*t*g t) g := by
  obtain ⟨r,k,r',i,y⟩ := u.both c h l
  refine ⟨(f (r+d)*g r - f r*g (r+d))/(d*g r*g (r+d)), ?_⟩
  intro t ti td
  have m := j t ti td r k r'
  dsimp
  have nd : d ≠ 0 := h.ne'
  field_simp
  linear_combination d * m

end
end Three.FastMesh
