module

public import EqualStep.Criterion
public import Survey.Examples

@[expose] public section
namespace StepTest
open Set Filter Topology Horizon Tilt Four Compass Survey EqualStep
open scoped Matrix
variable {m : Label→ℝ} {u : Row Label ℝ} {I : Set ℝ} {G : ℝ}
  {q v : ℝ→Row Label ℝ} {σ : Equiv.Perm Label} {x : Input}


lemma reordered (e : Separate m I q v u) (σ : Equiv.Perm Label) :
    Separate (m ∘ σ) I (fun t=>q t ∘ σ) (fun t=>v t ∘ σ) (u ∘ σ) := by
  refine ⟨⟨fun i=>e.run.mass (σ i),e.run.open_time,e.run.interval,
    fun t h i j r=>e.run.apart t h _ _ (σ.injective.ne r),?_,?_⟩,
    e.late,fun i j r=>e.away _ _ (σ.injective.ne r),?_⟩
  · exact fun t h=>hasDerivAt_pi.mpr fun i=>hasDerivAt_pi.mp (e.run.first t h) (σ i)
  · intro t h
    apply hasDerivAt_pi.mpr
    intro i
    have g:=hasDerivAt_pi.mp (e.run.second t h) (σ i)
    rw [force,←Equiv.sum_comp σ] at g
    exact g
  · exact tendsto_pi_nhds.mpr fun i=>tendsto_pi_nhds.mp e.limit (σ i)

lemma undo (h : Permutes (m ∘ σ) (u ∘ σ)) : Permutes m u := by
  obtain ⟨τ,⟨j,b⟩,p,f⟩:=h
  refine ⟨σ.symm.trans (τ.trans σ),⟨σ j,?_⟩,?_,?_⟩
  · simpa using σ.injective.ne b
  · intro i
    obtain ⟨r,rfl⟩:=σ.surjective i
    simpa using p r
  · intro i k
    obtain ⟨r,rfl⟩:=σ.surjective i
    obtain ⟨s,rfl⟩:=σ.surjective k
    simpa using f r s

theorem in_order (p : ∀ i, 0<m i) (g : 0<G) (e : Apart u)
    (d : Spaced (u ∘ σ)) (s : Realizable G m u) : Permutes m u := by
  obtain ⟨T,q,v,r⟩:=s
  have l : Separate (fun i=>G*m i) (Ioi T) q v u :=
    ⟨r.physical,eventually_gt_atTop _,e,r.linear⟩
  have y : ∀ᶠ t in atTop,Beam.leanOn (q t ∘ σ) := by
    filter_upwards [eventually_gt_atTop T] with t h
    obtain ⟨n,k,a⟩:=r.planar t h
    exact ⟨n,k,fun i j=>a (σ i) (σ j)⟩
  have z : ¬Plane (Ioi T) (fun t=>q t ∘ σ) := by
    rintro ⟨n,k,a⟩
    apply r.changes
    refine ⟨n,k,?_⟩
    intro t h i j
    simpa using a t h (σ.symm i) (σ.symm j)
  have b : ∀ i, 0<(m ∘ σ) i:=fun i=>p (σ i)
  exact undo (d.permutes b (reversal g b (reordered l σ) d y z).1)

end StepTest
