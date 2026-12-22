module

public import LineHorizon.Finite

@[expose] public section
namespace LineHorizon
noncomputable section
open scoped Matrix Classical
open Four Tilt Horizon Beam LineGuard LineCurve RealPatch Set Filter MvPolynomial

open LineMirror LineCensus

def ExactSite (u v : ℝ) :=
  ∀ m : Label→ℝ, (∀ i,0<m i) →
    (TurningAt m u v ↔ PairedOrder m ∧ v=u+2)

lemma exact_site {p q : Eqn} (f : Restricts p) (r : Residual q) {u v : ℝ}
    (x : 2<u) (y : u+2≤v) (n : aeval ![(u+2)/2,u+2] p≠0)
    (l : aeval ![u,v] q≠0) : ExactSite u v := by
  intro m b
  constructor
  · intro j
    have e:=(exact_at r x l).mp ⟨x,y,m,j⟩
    subst v
    obtain ⟨I,t,s,U,a,d,k,o⟩:=j
    exact ⟨Classical.byContradiction fun z=>n (f x a d k o z),rfl⟩
  rintro ⟨w,rfl⟩
  exact realize x b w

lemma on_line {p : Eqn} (h : Safe p) :
    {u:ℝ | aeval ![(u+2)/2,u+2] p=0}.Finite := by
  let d : Route := ![(Polynomial.X+2)*Polynomial.C (1/2),Polynomial.X+2]
  have e (x : ℝ) : atSite d x= ![(x+2)/2,x+2] := by
    funext i
    fin_cases i <;> simp [atSite,d,div_eq_mul_inv]
  have n : aeval d p≠0 := by
    have v:=LineCurve.pull d 4 p
    rw [e,show ((4:ℝ)+2)/2=3 by norm_num,show (4:ℝ)+2=6 by norm_num] at v
    intro z
    exact h.at36 (by rw [←v,z,Polynomial.eval_zero])
  apply (Polynomial.finite_setOfPred_isRoot n).subset
  intro x j
  change Polynomial.eval x (aeval d p)=0
  rw [LineCurve.pull,e]
  exact j

theorem nearby :
    ∃ E : Finset ℝ,∀ x:ℝ,x∉E → ∃ ε:ℝ,0<ε ∧
      ∀ u v:ℝ,|u-x|<ε → |v-(x+2)|<ε → 2<u → u+2≤v → ExactSite u v := by
  obtain ⟨p,s,f⟩:=LineHorizon.barrier
  obtain ⟨q,r⟩:=LineMirror.residual
  have T:=(on_line s).union (finite_along r.1)
  refine ⟨T.toFinset,?_⟩
  intro x n
  have n₀:=mt (T.mem_toFinset.mpr) n
  have a : aeval ![(x+2)/2,x+2] p≠0:=fun t=>n₀ (.inl t)
  have b : aeval ![x,x+2] q≠0:=fun t=>n₀ (.inr t)
  have k : Continuous (fun y:Fin 2→ℝ=> ![(y 0+2)/2,y 0+2]) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have o:=isOpen_ne_fun ((LineCurve.continuous p).comp k) (continuous_const (y:=(0:ℝ)))
  have w:=isOpen_ne_fun (LineCurve.continuous q) (continuous_const (y:=(0:ℝ)))
  obtain ⟨ε,j,h⟩:=Metric.mem_nhds_iff.mp ((o.inter w).mem_nhds (x:=![x,x+2]) ⟨a,b⟩)
  refine ⟨ε,j,?_⟩
  intro u v c d l e
  have z : ![u,v]∈Metric.ball ![x,x+2] ε := by
    rw [Metric.mem_ball,dist_pi_lt_iff j]
    intro i
    rw [Real.dist_eq]
    fin_cases i
    · exact c
    exact d
  exact exact_site f r l e (h z).1 (h z).2

end

end LineHorizon
