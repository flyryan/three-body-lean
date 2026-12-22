import PhaseRootsBarrier

/-! Exact interpretation of the polynomial law at every real tuple. Both signs may be needed. -/
namespace Three.PhaseRoots
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ} {k a d g u₀ v₀ : ℝ}

theorem lifts (l : ℓ≠0) (d : j=false → PhaseAltitude.Direction ℓ e) :
    Test m h ℓ t j e r ↔ Oriented m t j ℓ r ∧
      ∃ u v : ℝ, Lengths m h t j e r u v := by
  refine ⟨?_,fun ⟨a,_,_,f⟩=>⟨a,f.law_zero⟩⟩
  intro z
  have f:=base_ne l z
  have p:=base_pos f
  have y:=(lt_of_lt_of_le p (lower t r.1.pair)).ne'
  have a:baseSquare t r=(RealPhase.dist r.1.pair t)^2:=(base_sq t _).symm
  have b:sumSquare t r=(PhasePotential.span t r.1.pair)^2:=(span_sq t _).symm
  refine ⟨z.1,?_⟩
  cases j
  · have o:=square (r:=r) l (d rfl) z.1.1.1
    have n : orientedLength t e r≠0:=by
      intro k
      rw [k,zero_pow (by decide : 2≠0)] at o
      exact (Umbilic.pos f).ne' o
    have u : signed (core m t) (flank m t) (speed m t false r-h)
        (orientedLength t e r) (sumSquare t r)=0:=z.2
    rw [b] at u
    obtain ⟨v,q,g,s⟩:=directed n y u
    exact ⟨_,v,n,q,o,b.trans g,fun _=>rfl,s⟩
  have u : paired (core m t) (flank m t) (speed m t true r-h)
      (baseSquare t r) (sumSquare t r)=0:=z.2
  rw [a,b] at u
  obtain ⟨w,v,k,s,o,g,i⟩:=both p.ne' y u
  exact ⟨w,v,k,s,a.trans o,b.trans g,by simp,i⟩

end
end Three.PhaseRoots
