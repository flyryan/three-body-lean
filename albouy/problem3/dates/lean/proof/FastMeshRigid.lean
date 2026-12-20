import FastMeshRepeat

/-! An arbitrarily short translation forces a bounded family quotient to be constant. -/
namespace Three.FastMesh
noncomputable section
open Filter Topology RealPhase Set
variable {a b : ℝ} {S : Set ℝ}
variable {M : Submodule ℝ (ℝ → ℝ)}


def Rigid (a b d : ℝ) (M : Submodule ℝ (ℝ → ℝ)) :=
  ∀ f ∈ M, ∀ g ∈ M, Active a b g → Step a b d f g →
    ∃ c : ℝ, ∀ t ∈ Ioo a b, f t = c * g t

theorem small (k : M.FG) (c : ∀ f ∈ M, ContinuousOn f (Ioo a b))
    (y : a < b) :
    ∃ e : ℝ, 0 < e ∧ ∀ d, 0 < d → d < e → Rigid a b d M := by
  obtain ⟨e,h,u⟩ := space k c
  refine ⟨e,h,?_⟩
  intro d p q f fM g gM n j
  obtain ⟨z,i,t⟩ := starts y p
  have o : ∀ᶠ y in 𝓝 z, y ∈ Ioo a b ∧ y < a+d := inter_mem (isOpen_Ioo.mem_nhds i) (gt_mem_nhds t)
  obtain ⟨x,m,l,r⟩ := ((n z i).and_eventually o).exists
  refine ⟨f x / g x,?_⟩
  have v : f - (f x / g x) • g ∈ M := M.sub_mem fM (M.smul_mem _ gM)
  have w : ∀ t ∈ grid a b x d, (f - (f x / g x) • g) t = 0 := by
    rintro _ ⟨b,ν,rfl⟩
    have z := j.repeat p.le (c _ fM) (c _ gM) n ν x l b
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_zero,div_mul_eq_mul_div,
      eq_div_iff m]
    exact z
  intro t ti
  exact sub_eq_zero.mp (u (grid a b x d) (fun _ k => k.1)
     ((cover p r.le).thicker q.le) _ v w _ ti)

end
end Three.FastMesh
