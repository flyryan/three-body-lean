import PhaseAttainRate

/-! Every affordable signed pair is attained in the real polynomial zero set. -/
namespace Three.PhaseAttain
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseRegion PhaseMinimum PhasePrice 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {u v₀ J C D₀ : ℝ}

theorem realize (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : Live m h ℓ t j e)
    (q : Pay j (core m t) (flank m t) (toll m t j ℓ) h A R) :
    ∃ r : Snapshot, r∈SpinRates.states m (PhasePrice.actual m t h A R) ℓ t j
        (Place.bearing t r.1.pair) ∧
      ordinaryZeros (SpinRates.states m h ℓ t j e) r ∧ Lengths m h t j e r A R ∧
      (toll m t j ℓ/rho j A R < h+core m t/A+flank m t/R → Active t r) := by
  obtain ⟨r,i,ar⟩:=a
  have d : j=false → PhaseAltitude.Direction ℓ e:=by
    rintro rfl
    exact PhaseAltitude.direction i
  have g:=PhaseLift.necessary l w (h:=h) (ℓ:=ℓ) (j:=j) (e:=e) (r:=r) (fun _ b=>b r i)
  obtain ⟨X,Y,_,_,_,_,_,b,_⟩:=PhaseResolve.model l d g
  obtain ⟨P,k,u,v,f,o,p⟩:=PhaseAttain.arrange l w b q
  obtain ⟨U,z,y⟩:=choose l w k o
  have n:=induced l w z q.1 q.2.1 u v f
  have j₀:Oriented m t j ℓ (P,U):=
    ⟨z.2.1,(PhaseKinetic.spin_iff l w z.1.1.2.1 z.2.1).mp z.1.2.2⟩
  exact ⟨(P,U),z,PhaseReal.sufficient l w ⟨r,i,ar⟩
      ⟨j₀,n.law_zero⟩,n,fun x=>y (p x)⟩

end
end Three.PhaseAttain
