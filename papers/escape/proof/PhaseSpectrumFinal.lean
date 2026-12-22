import PhaseSpectrumEnergy

/-! Transfer to every regular ordinary arc. Energy here is measured on the comparison snapshot. -/
namespace Three.PhaseSpectrum
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseRegion PhaseMinimum PhasePrice 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {u v₀ J C D₀ : ℝ}

lemma source (a : Live m h ℓ t j e) :
    Energy m (SpinRates.states m h ℓ t j e) h := by
  obtain ⟨r,i,_⟩:=a
  exact inherent ⟨r,i,i.1.1,i.1.2.1⟩

lemma upper (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : Live m h ℓ t j e)
    (f : Energy m (SpinRates.states m h ℓ t j e) k) : k≤h := by
  obtain ⟨_,_,b,rfl⟩:=(energy_iff l w a).mp f
  exact (PhasePrice.bound m t h b.1 b.2.1).1

theorem transfer (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (c : m.CartesianMotion I p v) (i : s∈I)
    (d : (p s,v s)∈SpinRates.states m h ℓ t j e) (n : Active t (p s,v s)) :
    Energy m (arc I p v) k ↔ Energy m (SpinRates.states m h ℓ t j e) k := by
  simp only [Energy,ordinaryZeros,(PhaseRegion.ordinary l w c i d n).2.1]

theorem ordinary (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (c : m.CartesianMotion I p v) (i : s∈I)
    (d : (p s,v s)∈SpinRates.states m h ℓ t j e) (n : Active t (p s,v s)) :
    Energy m (arc I p v) k ↔ Attained j (core m t) (flank m t) (toll m t j ℓ) h k :=
  (transfer l w c i d n).trans (energy_iff l w ⟨_,d,n⟩)

end
end Three.PhaseSpectrum
