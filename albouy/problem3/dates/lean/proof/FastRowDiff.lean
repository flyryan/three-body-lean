import FastRowVisible

/-! Leading differences with an anchor that can be changed independently of the span. -/
namespace Three.FastRow
noncomputable section
open Filter Topology Set PoleClock
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {O U : Set E} {J : Set ℝ} {M : Submodule ℝ (ℝ → ℝ)}
variable {f g : ℝ × E → ℝ → ℝ} {x : E} {t : ℝ}

def wedge (f g : ℝ × E → ℝ → ℝ) (u : ℝ) : ℝ × E → ℝ → ℝ :=
  fun z t => f z t * g z u - g z t * f z u

def Lives (x : E) (h : ℝ × E → ℝ) := ¬∀ᶠ s : ℝ in 𝓝 0, h (s,x) = 0

def Different (J : Set ℝ) (x : E) (f g : ℝ × E → ℝ → ℝ) :=
  ∃ t ∈ J, ∃ v ∈ J, Lives x (fun z => wedge f g v z t)

theorem Different.more (c : Row O M f) (d : Row O M g)
    (j : x ∈ O) (r : Different J x f g) :
    ∀ᶠ y in 𝓝 x, Different J y f g := by
  obtain ⟨a,m,b,n,w⟩ := r
  filter_upwards [nearby ((c.anchored d b).slice a) j w] with y p
  exact ⟨a,m,b,n,p⟩

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem Different.second (r : Different J x f g) :
    ∃ u ∈ J, Lives x (fun z => g z u) := by
  obtain ⟨a,m,b,n,w⟩ := r
  by_contra! i
  apply w
  have y := not_not.mp (show ¬¬∀ᶠ s in 𝓝 (0:ℝ), g (s,x) a = 0 from i a m)
  have z := not_not.mp (show ¬¬∀ᶠ s in 𝓝 (0:ℝ), g (s,x) b = 0 from i b n)
  filter_upwards [y,z] with s p q
  simp [wedge,p,q]

/- Replacing the anchor by any point at which g stays nonzero preserves a witness. -/
theorem Different.change (r : Different J x f g)
    (v : ∀ᶠ s in 𝓝[>] (0:ℝ), g (s,x) t ≠ 0) (h : Row O M f)
    (k : Row O M g) (u : x ∈ O) :
    ∃ b ∈ J, Lives x (fun z => wedge f g t z b) := by
  obtain ⟨a,m,b,n,w⟩ := r
  have an : AnalyticAt ℝ (fun s : ℝ => wedge f g b (s,x) a) 0 :=
    (((h.anchored k b).slice a).analytic u).comp (f:=fun s : ℝ => (s,x)) (x:=(0:ℝ))
      (analyticAt_id.prod analyticAt_const)
  obtain ⟨l,r',i,z,p⟩ := an.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr w
  by_contra! i'
  have y := not_not.mp (show ¬¬∀ᶠ s in 𝓝 (0:ℝ), wedge f g t (s,x) a = 0 from i' a m)
  have q := not_not.mp (show ¬¬∀ᶠ s in 𝓝 (0:ℝ), wedge f g t (s,x) b = 0 from i' b n)
  obtain ⟨s,j,w',a',b',r'',g'⟩ := (v.and ((show ∀ᶠ s in 𝓝[>] (0:ℝ), (0:ℝ) < s from self_mem_nhdsWithin).and
    ((y.and (q.and ((i.continuousAt.eventually_ne z).and p))).filter_mono
       nhdsWithin_le_nhds))).exists
  have ne : s ≠ 0 := (show (0:ℝ) < s from w').ne'
  have ne' : wedge f g b (s,x) a ≠ 0 := by
    simp only [sub_zero,smul_eq_mul] at g'
    rw [g']
    exact mul_ne_zero (pow_ne_zero _ ne) r''
  apply ne'
  apply mul_left_cancel₀ j
  unfold wedge at a' b' ⊢
  linear_combination g (s,x) b * a' - g (s,x) a * b'

end
end Three.FastRow
