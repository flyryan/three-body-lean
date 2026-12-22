module

public import LineHorizon.Ratio

@[expose] public section
namespace LineHorizon
noncomputable section
open scoped Matrix Classical
open Four Tilt Horizon Beam LineGuard LineCurve RealPatch Set Filter MvPolynomial

open LineCensus Topology

/-- All scales, mass lists and positive choices of gravity use the same
ratio test. The order of the four masses is fixed here. -/
def Decides (x : ℝ) :=
  ∀ {m : Label→ℝ} {a b : ℝ}, (∀ i,0<m i) → 0<a → 0<b → b/a=x →
    (OptionAt m a b a ↔ PairedOrder m) ∧
      ∀ G:ℝ,0<G → (Allows G m a b a ↔ PairedOrder m)

lemma valid {P : Polynomial ℤ} (h : Classifies P) {x : ℝ}
    (n : Polynomial.aeval x P≠0) : Decides x := by
  intro m a b r t u e
  exact h r t u (by rw [e];exact n)

lemma rare {P : Polynomial ℤ} (h : P≠0) :
    {x:ℝ | Polynomial.aeval x P=0}.Finite := by
  have e : P.map (algebraMap ℤ ℝ)≠0 :=
    (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℤ ℝ)).mpr h
  refine (Polynomial.finite_setOfPred_isRoot e).subset ?_
  intro x q
  change Polynomial.aeval x P=0 at q
  change Polynomial.eval x (P.map (algebraMap ℤ ℝ))=0
  rwa [Polynomial.eval_map,←Polynomial.aeval_def]

/-- A finite set of algebraic exceptions independent of all masses.
The set could be empty. The progression is excluded from it. -/
theorem finite :
    ∃ P : Polynomial ℤ, P≠0 ∧ Polynomial.aeval (1:ℝ) P≠0 ∧
      ∃ E : Finset ℝ, (1:ℝ)∉E ∧
        (∀ t:ℝ, t∈E ↔ Polynomial.aeval t P=0) ∧ ∀ t:ℝ,t∉E → Decides t := by
  obtain ⟨P,a,h⟩:=criterion
  have b : P≠0:=fun g=>a (by rw [g,map_zero])
  have r:=rare b
  exact ⟨P,b,a,r.toFinset,fun t=>a (r.mem_toFinset.mp t),
    fun _=>r.mem_toFinset,fun _ t=>valid h (fun j=>t (r.mem_toFinset.mpr j))⟩

theorem generic {x:ℝ} (k : Transcendental ℤ x) : Decides x := by
  obtain ⟨P,a,h⟩:=criterion
  exact valid h fun e=>k ⟨P,fun g=>a (by rw [g,map_zero]),e⟩

/-- There is one neighbourhood of equal spacing that works
simultaneously for all masses, launch data and scales. -/
theorem window :
    ∃ ε:ℝ,0<ε ∧ ∀ r:ℝ,|r-1|<ε → Decides r := by
  obtain ⟨_,_,_,E,k,_,h⟩:=finite
  obtain ⟨r,b,c⟩:=Metric.mem_nhds_iff.mp
    (E.finite_toSet.isClosed.isOpen_compl.mem_nhds (x:=(1:ℝ)) k)
  refine ⟨r,b,fun t e=>h t ?_⟩
  exact c (a:=t) (by rw [Metric.mem_ball,Real.dist_eq];exact e)

end

end LineHorizon
