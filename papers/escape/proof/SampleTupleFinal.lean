import SampleTupleMetric

/-! Test any ideal of phase polynomials at an ordinary relative state. -/
namespace Three.SampleTuple
noncomputable section
open RealPhase SampleTerm
variable {ι κ : Type}


variable {X Y : Input ι Point}

theorem symbols (a : Row X) (b : Row Y) :
    Row (fun s t x => TailPair.scalar (X s t x,Y s t x)) := by
  intro i
  rcases i with i|i|i|i
  · exact a i
  · exact b i
  · exact a.length (ix i)
  exact (a.length (ix i)).inv

lemma symbol_test (J : Ideal Phase) {r : State} (h : Apart r.1) :
    J.comap fromSymbols ≤ RingHom.ker (MvPolynomial.eval (TailPair.scalar r)) ↔
    J ≤ RingHom.ker (RealPhase.observe r) := by
  constructor
  · intro w p g
    obtain ⟨f,rfl⟩ := RealPhase.onto p
    rw [RingHom.mem_ker,ExitCone.at_symbols h]
    exact w (show f ∈ J.comap fromSymbols from g)
  intro w f g
  rw [RingHom.mem_ker,←ExitCone.at_symbols h]
  exact w (show fromSymbols f ∈ J from g)

theorem equations (a : Row X) (b : Row Y) (J : Ideal Phase) :
    SampleTerm.Rule (fun s t x => Apart (X s t x) ∧
      J ≤ RingHom.ker (RealPhase.observe (X s t x,Y s t x))) := by
  have k := SampleGraph.kernel (ι:=ι) (J.comap fromSymbols)
    (fun s t x => MvPolynomial.eval (TailPair.scalar (X s t x,Y s t x)))
    (fun p => (symbols a b).poly p)
  exact (a.clear.both k).congr fun _ _ _ => and_congr_right fun g => symbol_test J g

end
end Three.SampleTuple
