module

public import LineCurve.Barrier

@[expose] public section
namespace LineCurve
noncomputable section
open scoped Matrix Classical
open RealPatch Set Filter MvPolynomial
open Four Horizon Beam LineGuard


abbrev Route := Fin 2→Polynomial ℝ

def atSite (d : Route) (t : ℝ) := fun i=>(d i).eval t

lemma pull (d : Route) (t : ℝ) (p : Eqn) :
    Polynomial.eval t (aeval d p)=aeval (atSite d t) p := by
  induction p using MvPolynomial.induction_on with
  | C n =>
    simp only [aeval_C,algebraMap_int_eq,Int.coe_castRingHom]
    exact map_intCast (Polynomial.evalRingHom t) n
  | add u v hu hv => simp only [map_add,Polynomial.eval_add,hu,hv]
  | mul_X u i hu => simp only [map_mul,aeval_X,Polynomial.eval_mul,hu];rfl

lemma uniform_degree (p : Eqn) :
    ∃ N : ℕ,∀ (d : Route) (k : ℕ), (∀ i,(d i).natDegree≤k) →
      (aeval d p).natDegree≤N*k := by
  induction p using MvPolynomial.induction_on with
  | C n =>
    refine ⟨0,fun d _ _=>?_⟩
    rw [aeval_C]
    change (n:Polynomial ℝ).natDegree≤_
    rw [← map_intCast (Polynomial.C : ℝ→+*Polynomial ℝ),Polynomial.natDegree_C]
    exact Nat.zero_le _
  | add u v hu hv =>
    obtain ⟨n,a⟩:=hu
    obtain ⟨m,b⟩:=hv
    refine ⟨n+m,fun d k e=>?_⟩
    rw [map_add,add_mul]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      ((a d k e).trans (Nat.le_add_right _ _)) ((b d k e).trans (Nat.le_add_left _ _)))
  | mul_X u i hu =>
    obtain ⟨n,a⟩:=hu
    refine ⟨n+1,fun d k e=>?_⟩
    rw [map_mul,aeval_X,add_mul,one_mul]
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (a d k e) (e i))

/-- At most N times the path degree exceptions on any polynomial path
through any site satisfying the two independent reduction conditions. -/
theorem paths :
    ∃ N : ℕ, ∀ (d : Route) (k : ℕ), (∀ i,(d i).natDegree≤k) →
      ∀ (H : LineChart.Frame) (t₀ : ℝ), LineSite.Chart H → LineFold.Chart H →
        atSite d t₀= ![H.u,H.v] →
      ∃ B : Finset ℝ, B.card≤N*k ∧ ∀ t, t∉B →
        ∀ (G : LineChart.Frame) {m : Label→ℝ} {I : Set ℝ} {q v : ℝ → Four.Row Label ℝ}
          {U : Four.Row Label ℝ}, atSite d t= ![G.u,G.v] → 2≤G.v-G.u →
          Separate m I q v U → InOrder U G.u G.v →
          (∀ᶠ r in atTop,leanOn (q r)) → Plane I q := by
  obtain ⟨p,a,w⟩:=barrier
  obtain ⟨N,b⟩:=uniform_degree p
  refine ⟨N,?_⟩
  intro d k r H t₀ s l j
  have e:aeval d p≠0 := by
    intro z
    apply a.misses s l
    rw [←j,←pull,z,Polynomial.eval_zero]
  refine ⟨(aeval d p).roots.toFinset,(Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (b d k r)),?_⟩
  intro t n G m I q v U x g y o h
  apply outside w g y o h
  intro u
  apply n
  rw [Multiset.mem_toFinset,Polynomial.mem_roots e,Polynomial.IsRoot,pull,x]
  exact u

end

end LineCurve
