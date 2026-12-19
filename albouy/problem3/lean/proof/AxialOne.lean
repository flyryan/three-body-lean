import AxialTransverse

/-! At position height one every position identity passes the first-order test automatically. A covariance check also excludes a family consisting entirely of lineups. -/
namespace Three.Axial
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {m : Data} {h : ℝ} {t : Edge} {S : Set Snapshot} {r : Snapshot}


open MvPolynomial
theorem automatic (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (a : Match m t S) (j : (positionEquations S).height=1) : tangent S := by
  have v : ∀ r∈S, m.Valid r := fun _ i => (s i).1
  have f := (same_prime s).mp p
  obtain ⟨r,i⟩ := has_snapshot f
  obtain ⟨D,d,b⟩ := transverse (v r i) i t
  have e (x) : x∈positionEquations S ↔ embedQ x∈equationsOf S := by
    rw [Tilt.proj_eq v];rfl
  have g := regular f e (Tilt.pos_prime s p) j d (m.law.pre embedQ)
    (normal_value a) b (normal_time s a)
  exact (tangent_iff v).mpr fun x u => g x ((e x).mpr u)

lemma shifts (t) (y : V ℝ) :
    ∃ D : R → R, Law D ∧ D ∘ axis t true X=C ∘ y := by
  let v := arrange t 0 y
  let D : R → R := derivVec (C ∘ v)
  have d : Law D := deriv_law _
  refine ⟨D,d,?_⟩
  rw [diff d,show D ∘ X=C ∘ v from funext (derivVec_X _),←hom]
  exact congrArg (C ∘ ·) (base_alt t 0 y).2

theorem altitude (p : (positionEquations S).IsPrime)
    (j : (positionEquations S).height=1) (t) :
    ∃ r∈S, H t r.1.pair≠0 := by
  by_contra! k
  let J := positionEquations S
  let y : V R := axis t true X
  have a (i) : y i∈J := by
    intro r u
    have e : eval r.1.pair ∘ y=0 := by
      rw [show y=axis t true X from rfl,hom,show eval r.1.pair ∘ (X : Idx → R)=
        r.1.pair from funext eval_X]
      exact k _ u
    exact congrFun e i
  obtain ⟨D,d,e⟩ := shifts t (unit 0)
  obtain ⟨T,g,f⟩ := shifts t (unit 1)
  have n : D (y 0)=1 := (congrFun e 0).trans (by simp [unit])
  have u : T (y 0)=0 := (congrFun f 0).trans (by simp [unit])
  have w : T (y 1)=1 := (congrFun f 1).trans (by simp [unit])
  have b : D (y 0)∉J := by rw [n];exact p.one_notMem
  have z : T (y 0)∈J := by rw [u];exact J.zero_mem
  have l := regular p (fun _ => Iff.rfl) p j d g (a 0) b z _ (a 1)
  rw [w] at l
  exact p.one_notMem l

end
end Three.Axial
