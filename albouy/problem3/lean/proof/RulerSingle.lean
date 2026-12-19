import RulerQuintic

/-! One real ratio works for the whole prime family. Passing from a finite menu of possible ratios to a single ratio uses only the real position ideal. -/
namespace Three.Ruler
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot} {t : ℝ}


open MvPolynomial
lemma choose_one {ι : Type} {A : Set ι} (f : A.Finite)
    (p : (positionEquations S).IsPrime) (g : ι → R)
    (v : ∀ r∈S, ∃ a∈A, eval r.1.pair (g a)=0) :
    ∃ a∈A, g a∈positionEquations S := by
  classical
  by_contra! w
  have u (b : Finset ι) (k : ∀ i∈b, i∈A) : ∏ i∈b, g i∉positionEquations S := by
    induction b using Finset.induction_on with
    | empty => rw [Finset.prod_empty];exact p.one_notMem
    | @insert i b n ih =>
      rw [Finset.prod_insert n]
      exact p.mul_notMem (w i (k _ (Finset.mem_insert_self _ _)))
        (ih (fun a z => k a (Finset.mem_insert_of_mem z)))
  apply u f.toFinset (by simp)
  intro r j
  obtain ⟨a,z,e⟩ := v r j
  rw [map_prod]
  exact Finset.prod_eq_zero (f.mem_toFinset.mpr z) e

def test (t : ℝ) : R := (x X ⋆₃ y X)-C t*(x X ⋆₃ x X)

lemma criterion (v : m.Valid r) (t) :
    eval r.1.pair (test t)=0 ↔ ratio r.1.pair=t := by
  have a : eval r.1.pair ∘ x (X : Idx → R)=x r.1.pair :=
    congrArg x (show eval r.1.pair ∘ X=r.1.pair from funext eval_X)
  have b : eval r.1.pair ∘ y (X : Idx → R)=y r.1.pair :=
    congrArg y (show eval r.1.pair ∘ X=r.1.pair from funext eval_X)
  rw [test,map_sub,map_mul,eval_C,map_dot,map_dot,a,b,sub_eq_zero,
    ratio,div_eq_iff (norm_positive (x_ne v)).ne']

theorem same (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (l : ℓ≠0) (a : Straight S) :
    ∃ t, central m t ∧ ∀ r∈S, Alike m r t := by
  have g := alike s p u l a
  obtain ⟨t,j,w⟩ := choose_one (central_finite m) (Tilt.pos_prime s p) test
    (fun r i => ⟨_,(g _ i).central (s i).1,(criterion (s i).1 _).mpr rfl⟩)
  refine ⟨t,j,fun r i => ?_⟩
  rw [←(criterion (s i).1 _).mp (w r i)]
  exact g r i

end
end Three.Ruler
