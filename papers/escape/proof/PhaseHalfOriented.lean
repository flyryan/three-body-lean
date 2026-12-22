import PhaseHalfOffer

/-! Every lower energy occurs with the original directed base and a changing state. -/
namespace Three.PhaseHalf
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseRegion PhaseMinimum PhasePrice PhaseSpectrum 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {u v₀ J C D₀ : ℝ} {d δ K : ℝ}

lemma bearing (l : ℓ≠0) (b : PhaseAltitude.Direction ℓ e)
    (x : Aligned t false ℓ r.1.pair) (d : Lengths m h t false e r A R)
    (a : 0<A) : Place.bearing t r.1.pair=e := by
  have y:=along_axis l b (x:=B t r.1.pair) x.1
  have u:e ⋆₃ B t r.1.pair=A:=d.2.2.2.2.1 rfl
  rw [u] at y
  rw [Place.bearing,Place.normed,(sizes d).1,abs_of_pos a,y,inv_smul_smul₀ a.ne']

theorem same (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (b : PhaseAltitude.Direction ℓ e) (n : k<h) :
    ∃ r∈SpinRates.states m k ℓ t false e, Active t r ∧
      ordinaryZeros (SpinRates.states m h ℓ t false e) r := by
  have q:0<(h-k)/2:=half_pos (sub_pos.mpr n)
  obtain ⟨A,R,i,p,_,z,x⟩:=PhaseHalf.lower h (core_pos m t) (flank_pos m t)
    (toll_pos m t false l) q
  obtain ⟨r,d,g,f,u⟩:=PhaseAttain.realize l w ((PhaseAltitude.live l w).mpr b) i
  have v:PhasePrice.actual m t h A R=k:=z.trans (by ring)
  have c:=bearing l b d.2.1.1 f p
  rw [v,c] at d
  exact ⟨r,d,u x,g⟩

end
end Three.PhaseHalf
