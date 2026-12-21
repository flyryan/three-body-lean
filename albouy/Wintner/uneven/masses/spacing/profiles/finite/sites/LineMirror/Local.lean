module

public import LineMirror.Residual

@[expose] public section
namespace LineMirror
noncomputable section
open scoped Matrix Classical
open Four Horizon Beam LineGuard LineCurve Set Filter Topology


open MvPolynomial

lemma box {q : Eqn} (r : Residual q) {x : ℝ} (h : aeval ![x,x+2] q≠0) :
    ∃ ε : ℝ, 0<ε ∧ ∀ u v : ℝ, |u-x|<ε → |v-(x+2)|<ε →
      2<u → (Possible u v ↔ v=u+2) := by
  have o : IsOpen (region q):=isOpen_ne_fun (LineCurve.continuous q) continuous_const
  obtain ⟨ε,w,c⟩:=Metric.mem_nhds_iff.mp (o.mem_nhds (x:=![x,x+2]) h)
  refine ⟨ε,w,fun u v a f g=>exact_at r g ?_⟩
  apply c (a:=![u,v])
  rw [Metric.mem_ball,dist_pi_lt_iff w]
  intro i
  rw [Real.dist_eq]
  fin_cases i
  · exact a
  exact f

/-- On the ordered side of the mirror the answer is exact locally,
except possibly at finitely many points along the mirror itself. -/
theorem local_test :
    ∃ S : Finset ℝ, ∀ x : ℝ, x∉S →
      ∃ ε : ℝ, 0<ε ∧ ∀ u v : ℝ, |u-x|<ε → |v-(x+2)|<ε →
        2<u → u+2≤v → ((∃ m, TurningAt m u v) ↔ v=u+2) := by
  obtain ⟨q,r⟩:=residual
  refine ⟨(finite_along r.1).toFinset,fun x h=>?_⟩
  have b : ![x,x+2]∈region q :=
    fun z=>h ((finite_along r.1).mem_toFinset.mpr z)
  obtain ⟨ε,w,c⟩:=box r (x:=x) b
  refine ⟨ε,w,fun u v a d g t=>?_⟩
  exact ⟨fun j=>(c u v a d g).mp ⟨g,t,j⟩,fun e=>((c u v a d g).mpr e).2.2⟩

/-- If x is transcendental, it cannot be one of the exceptional values. -/
theorem across {x : ℝ} (d : Transcendental ℤ x) :
    ∃ ε : ℝ, 0<ε ∧ ∀ u v : ℝ, |u-x|<ε → |v-(x+2)|<ε →
      2<u → (Possible u v ↔ v=u+2) := by
  obtain ⟨q,r⟩:=residual
  exact box r (fun z=>d ⟨along q,r.1,(read_along q x).trans z⟩)

end

end LineMirror
