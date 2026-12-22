import PhaseCutFinal

/-! A single strictly affordable wrong sign persists over an interval of actual energies. -/
namespace Three.PhaseSpread
noncomputable section
open PhasePrice PhaseSpectrum PhaseWindow PhaseCut Filter Topology
variable {a b c d J x y k h A R δ u v : ℝ}


lemma scale (g : Leak c d J h x y) :
    ∀ᶠ s in 𝓝 (1:ℝ), Leak c d J h (s*x) (s*y) ∧
      level c d h (s*x) (s*y)=h+s*(level c d h x y-h) := by
  obtain ⟨⟨p,q,r,_⟩,z,t⟩:=g
  have a:∀ᶠ s in 𝓝 (1:ℝ), J*(s*x)^2<h+c*(s*x)+d*(s*y):=by
    have b:Continuous (fun s:ℝ=>h+c*(s*x)+d*(s*y)-J*(s*x)^2):=by fun_prop
    have e:0<(fun s:ℝ=>h+c*(s*x)+d*(s*y)-J*(s*x)^2) 1:=by simpa using sub_pos.mpr t
    filter_upwards [b.continuousAt.eventually (lt_mem_nhds e)] with s i
    exact sub_pos.mp i
  filter_upwards [a,lt_mem_nhds (show (0:ℝ)<1 from one_pos)] with s i n
  have u:level c d h (s*x) (s*y)=h+s*(level c d h x y-h):=by
    unfold level
    rw [abs_mul,abs_mul,abs_of_pos n]
    ring
  refine ⟨⟨⟨mul_ne_zero n.ne' p,mul_ne_zero n.ne' q,?_,i.le⟩,?_,i⟩,u⟩
  · rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left r (abs_nonneg s)
  rw [u]
  exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg n (sub_neg.mpr z))

theorem band (g : Leak c d J h x y) :
    ∀ᶠ k in 𝓝 (level c d h x y), ∃ u v, Leak c d J h u v ∧ level c d h u v=k := by
  let A:=level c d h x y
  have b:A-h≠0:=(sub_neg.mpr g.2.1).ne
  let f:=fun k=>(k-h)/(A-h)
  have d₁:ContinuousAt f A:=by unfold f; fun_prop
  have e:Tendsto f (𝓝 A) (𝓝 1):=by
    have k:f A=1:=div_self b
    exact k ▸ d₁
  filter_upwards [e.eventually (scale g)] with k p
  refine ⟨_,_,p.1,p.2.trans ?_⟩
  change h+(k-h)/(A-h)*(A-h)=k
  rw [div_mul_cancel₀ _ b]
  ring

end
end Three.PhaseSpread
