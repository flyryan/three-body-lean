module

public import LineMirror.Factor

@[expose] public section
namespace LineMirror
noncomputable section
open scoped Matrix Classical
open Four Horizon Beam LineGuard LineCurve Set Filter Topology


open MvPolynomial

/-- Covers the motions whose two outer gaps are unequal. -/
def Residual (q : Eqn) :=
  along q ≠ 0 ∧ ∀ {u v : ℝ}, Possible u v → v≠u+2 → aeval ![u,v] q=0

lemma finite_along {q : Eqn} (n : along q≠0) :
    {u:ℝ | aeval ![u,u+2] q=0}.Finite := by
  have e : (along q).map (algebraMap ℤ ℝ)≠0 :=
    (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℤ ℝ)).mpr n
  refine (Polynomial.finite_setOfPred_isRoot e).subset ?_
  intro x h
  change aeval ![x,x+2] q=0 at h
  rw [←read_along,Polynomial.aeval_def] at h
  change Polynomial.eval x ((along q).map (algebraMap ℤ ℝ))=0
  rw [Polynomial.eval_map]
  exact h

theorem factor {p : Eqn} (n : p≠0) (k : Barrier p) :
    ∃ (r : ℕ) (q : Eqn),0<r ∧ p=gap^r*q ∧ Residual q := by
  obtain ⟨r,q,e,a⟩:=split n
  refine ⟨r,q,?_,e,a,?_⟩
  · by_contra! l
    have d : p=q:=by simpa [Nat.eq_zero_of_le_zero l] using e
    obtain ⟨s,B⟩:=(finite_along a).bddAbove
    obtain ⟨x,X⟩:=exists_gt (max 2 s)
    have y:=restricted (possible ((le_max_left _ _).trans_lt X)) k
    rw [d] at y
    exact (not_le.mpr ((le_max_right _ _).trans_lt X)) (B (a:=x) y)
  intro u v s w
  have h:=restricted s k
  rw [e,map_mul,map_pow,read_gap] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero r (by intro j;apply w;linarith))

theorem residual : ∃ q : Eqn, Residual q := by
  obtain ⟨p,s,k⟩:=barrier
  obtain ⟨_,q,_,_,a⟩:=factor s.nonzero k
  exact ⟨q,a⟩

lemma exact_at {q : Eqn} (a : Residual q) {u v : ℝ} (b : 2<u)
    (x : aeval ![u,v] q≠0) : Possible u v ↔ v=u+2 := by
  refine ⟨fun s=>Classical.byContradiction (fun n=>x (a.2 s n)),?_⟩
  rintro rfl
  exact possible b

end

end LineMirror
