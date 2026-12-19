import FreedomSampling

/-! For any single rate which is unconstrained by the positions
alone, knowing that rate gives a generically finite list of full
velocity triples in the middle case. -/
namespace Three.RealPhase.Data
noncomputable section
open Restriction MvPolynomial Freedom
variable {S : Set Snapshot} {m : Data} {h : ℝ} {ℓ : V ℝ}

def finiteAfter (S : Set Snapshot) (i : Idx) : Prop :=
  ∃ g : Polynomial R, (∃ r∈S, readOne r.1 (r.2.pair i) g≠0) ∧
    ∀ (q : Triple) (x : ℝ), readOne q x g≠0 →
      Set.Finite {v : Triple | (q,v)∈S ∧ v.pair i=x}

lemma Freedom.roots_after (s : S ⊆ m.shell h ℓ) (i : Idx)
    (f : Idx → Polynomial (Polynomial R)) (k : ∀ j, pair i j (f j)∈equations S)
    (d : Idx → ℕ) (q : Triple) (x : ℝ)
    (b : readOne q x (∏ j, (f j).coeff (d j))≠0) :
    Set.Finite {v : Triple | (q,v)∈S ∧ v.pair i=x} := by
  classical
  let F (j) := (f j).map (readOne q x)
  have n (j) : F j≠0 := by
    intro e
    have z : (readOne q x) ((f j).coeff (d j))=0 := by
      rw [←Polynomial.coeff_map]
      change (F j).coeff (d j)=0
      rw [e,Polynomial.coeff_zero]
    apply b
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) z
  let roots (j) : Set ℝ := {t | (F j).IsRoot t}
  have z : Set.Finite {v : Point | ∀ j, v j∈roots j} :=
    Set.Finite.pi' (fun j => Polynomial.finite_setOfPred_isRoot (n j))
  apply (z.image m.body).subset
  rintro t ⟨w,r⟩
  refine ⟨t.pair,?_,m.centered_body (s w).1.2.2⟩
  intro j
  have a := (Freedom.mem.mp (k j)) (q,t) w
  rw [read_both] at a
  change Polynomial.eval (t.pair j) ((f j).map (readOne q (t.pair i)))=0 at a
  rw [r] at a
  exact a

theorem one_rate_suffices (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (t : (positionEquations S).height+5≤(cartEquations S).height)
    {i : Idx} (u : ¬rateEquation S i) : finiteAfter S i := by
  classical
  have g := Freedom.valid p
  rw [←Freedom.counted,←Freedom.positions] at t
  choose f d a b using sample_coeff g t (i:=i) (fun w => u ((Freedom.physical _).mp w))
  refine ⟨∏ j, (f j).coeff (d j),?_,roots_after s i f a d⟩
  by_contra! k
  apply produce g i b Finset.univ
  apply Freedom.mem.mpr
  intro r w
  have l := DFunLike.congr_fun (Freedom.read_scalar i r) (∏ j, (f j).coeff (d j))
  exact l.trans (k r w)

end
end Three.RealPhase.Data
