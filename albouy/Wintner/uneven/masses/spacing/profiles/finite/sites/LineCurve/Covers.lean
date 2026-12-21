module

public import LineCurve.Marks

@[expose] public section
namespace LineCurve
noncomputable section
open scoped Matrix Classical
open RealPatch Set Filter MvPolynomial


open LineGuard

lemma witnessed {A : ValuationSubring ℝ} {p : ℕ} [Fact (Nat.Prime p)]
    {x : Fin 2→ℝ} {f : ZMod p →+* FieldAt A}
    (h : ∀ i, Over A (x i) (f (center i))) (z : Eqn) :
    Over A (aeval x z) (f (residues p z)) := by
  unfold residues
  induction z using MvPolynomial.induction_on with
  | C n =>
    simp only [aeval_C,algebraMap_int_eq,Int.coe_castRingHom,map_intCast]
    exact Over.int n
  | add u v hu hv => simp only [map_add];exact hu.add hv
  | mul_X u i hu => simp only [map_mul,aeval_X];exact hu.mul (h i)

lemma Safe.misses {z : Eqn} (s : Safe z) {G : LineChart.Frame}
    (a : LineSite.Chart G) (b : LineFold.Chart G) :
    aeval ![G.u,G.v] z≠0 := by
  obtain ⟨p,q,rfl,k,e⟩:=s
  rw [map_mul]
  apply mul_ne_zero
  · obtain ⟨A,c,t⟩:=a
    have r (i : Fin 2) :
        Over A (![G.u,G.v] i) (LineSite.inject31 (FieldAt A) (center i)) := by
      fin_cases i
      · exact t.x
      exact t.y
    exact (witnessed r p).nonzero ((map_ne_zero _).mpr k)
  obtain ⟨A,c,t⟩:=b
  have r (i : Fin 2) : Over A (![G.u,G.v] i) (prime (FieldAt A) (center i)) := by
    fin_cases i
    · exact t.x
    exact t.y
  exact (witnessed r q).nonzero ((map_ne_zero _).mpr e)

lemma Safe.at36 {z : Eqn} (s : Safe z) : aeval ![(3:ℝ),6] z≠0 :=
  by
    have k:=s.misses LineSite.exact_sites LineFold.exact_sites
    dsimp only at k
    exact k

lemma Safe.nonzero {z : Eqn} (s : Safe z) : z≠0 := by
  intro k
  exact s.at36 (by rw [k,map_zero])

end

end LineCurve
