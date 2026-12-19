module

public import Lane.List

@[expose] public section
noncomputable section
namespace Lane
open Set Filter Topology Polynomial

open Four Tilt Horizon
open scoped Matrix
open Outbound.Example
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℝ} {u b : Row ι ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {i j a b₁ c d o l : ι}

omit [DecidableEq ι] in
lemma necessary (s : Separate m I q v u) (g : Gives m q u b) (p : Plane I q) :
    ∃ n : V ℝ,n≠0 ∧ (∀ i j,(u i-u j) ⬝ᵥ n=0) ∧ ∀ i j,(b i-b j) ⬝ᵥ n=0 := by
  obtain ⟨x,w,t⟩ := p
  have z {r : ℝ → Row ι ℝ} {l : Row ι ℝ}
      (f : Tendsto r atTop (𝓝 l))
      (e : ∀ t∈I,∀ i j,(r t i-r t j) ⬝ᵥ x=0) : ∀ i j,(l i-l j) ⬝ᵥ x=0 := by
    intro i j
    have m := (tendsto_pi_nhds.mp f i).sub (tendsto_pi_nhds.mp f j)
    have c : Continuous (fun y : V ℝ=>y ⬝ᵥ x) := by simp only [Matrix.vec3_dotProduct]; fun_prop
    exact tendsto_nhds_unique ((c.tendsto _).comp m)
      (tendsto_const_nhds.congr' (s.late.mono fun t h => (e t h i j).symm))
  have a : ∀ i j,(u i-u j) ⬝ᵥ x=0 := by
    apply z s.limit
    intro k e i j
    rw [atScale,Pi.smul_apply,Pi.smul_apply,←smul_sub,smul_dotProduct,t k e,smul_zero]
  have f (i) : force m u i ⬝ᵥ x=0 := by
    simp only [force,sum_dotProduct,smul_dotProduct,a,smul_zero,Finset.sum_const_zero]
  refine ⟨x,w,a,z g.tend ?_⟩
  intro k e i j
  rw [corrected,Pi.add_apply,Pi.add_apply,Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,
    Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,add_sub_add_comm,sub_sub_sub_comm,
    ←smul_sub,←smul_sub,add_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct,t k e,
    a,sub_dotProduct (force m u i),f,f,sub_zero,smul_zero,smul_zero,sub_zero,add_zero]


namespace Mark
variable (s : Mark ι)
omit [Fintype ι] in
lemma flat (h : Linked s.swap X false u) : Beam.leanOn u := by
  obtain ⟨n,t,e,g⟩ := Outbound.Example.normal (u s.a-u s.c)
  have t₀ (i : ι) :
      (u i-u s.c) ⬝ᵥ n= -((u (s.swap i)-u s.c) ⬝ᵥ n) := by
    rw [h i s.c,Crown.shadow _ _ e,show s.swap s.c=s.c from Equiv.swap_apply_of_ne_of_ne s.ca s.cb]
  have d (i : ι) : (u i-u s.c) ⬝ᵥ n=0 := by
    rcases eq_or_ne i s.a with w|w
    · rwa [w]
    rcases eq_or_ne i s.b with k|k
    · rw [k,t₀ s.b,swap,Equiv.swap_apply_right,g,neg_zero]
    have r := t₀ i
    rw [swap,Equiv.swap_apply_of_ne_of_ne w k] at r
    linarith
  refine ⟨n,t,fun i j=>?_⟩
  rw [←sub_sub_sub_cancel_right (u i) (u j) (u s.c),sub_dotProduct,d,d,sub_self]

lemma changing (w : Separate m I q v s.velocity) (g : Gives m q s.velocity s.shift) :
    ¬Plane I q := by
  intro p
  obtain ⟨n,l,y,e⟩ := necessary w g p
  obtain ⟨A,_,B,D,t⟩ := s.examples
  have d := y s.d s.c
  have a := y s.a s.c
  have b := e s.a s.c
  rw [A,B,sub_zero] at a
  rw [D,B,sub_zero] at d
  norm_num [shift,Y₀,s.ca,s.cb,Matrix.vec3_dotProduct] at a b d
  apply l
  funext i
  change _=0
  fin_cases i
  · exact d.resolve_left t.ne'
  · exact a
  exact b
end Mark

end Lane
