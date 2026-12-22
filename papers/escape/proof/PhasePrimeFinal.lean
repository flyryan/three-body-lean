import PhasePrimeScarce

/-! The whole rotating family, without fixing energy or axial bearing, has prime Cartesian ideal. -/
namespace Three.PhasePrime
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ} {F : CartesianRing}


theorem irreducible (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (j : Bool) : (cartEquations (whole m ℓ t j)).IsPrime := by
  obtain ⟨e,p⟩:=plenty l w j
  constructor
  · intro d
    obtain ⟨r,a,_⟩:=p 1 one_pos
    have u:(1:CartesianRing)∈cartEquations (whole m ℓ t j):=by rw [d];trivial
    exact one_ne_zero ((map_one _).symm.trans (u r (PhaseWhole.subset l w a)))
  intro f g v
  by_contra! h
  have fin:=(scarce l w h.1 e).union (scarce l w h.2 e)
  apply Set.Ioi_infinite (0:ℝ) (fin.subset ?_)
  intro k d
  have i:=p k d
  have a:=(geometry l w i).2.2.2.1
  rcases a.mem_or_mem (show f*g∈cartEquations (SpinRates.states m k ℓ t j e)
      from fun _ b=>v _ (PhaseWhole.subset l w b)) with x|y
  · exact .inl ⟨i,x⟩
  exact .inr ⟨i,y⟩


theorem lower_seed (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : LineComplete.polynomial m S) (u : m.Persists S) (v : ∀ r∈S,m.Valid r)
    (b : h∈seen m ℓ t false e S) (k : ℝ) (n : k<h) : k∈seen m ℓ t false e S := by
  obtain ⟨o,d⟩:=fills l w a.sliced u b
  obtain ⟨r,i,y,g⟩:=PhaseHalf.same l w ((PhaseAltitude.live l w).mp o) n
  exact ⟨r,(equations v).mp a r i.1.1 (fun _ f=>g _ (fun _ j=>f _ (d j))),i,y⟩

theorem altitude (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : LineComplete.polynomial m S) (u : m.Persists S) (v : ∀ r∈S,m.Valid r)
    (b : r∈whole m ℓ t false) (i : r∈S) : whole m ℓ t false ⊆ S := by
  have f:=PhasePrice.member l w b.1 b.2 rfl
  apply forces l w a u v (e:=Place.bearing t r.1.pair)
  have p:m.energy r.1 r.2∈seen m ℓ t false (Place.bearing t r.1.pair) S:=
    ⟨r,i,f,PhaseAltitude.active l w f⟩
  exact (Set.Iio_infinite (m.energy r.1 r.2)).mono (fun _ n=>lower_seed l w a u v p _ n)

theorem minimal (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : LineComplete.polynomial m S) (u : m.Persists S)
    (v : S ⊆ whole m ℓ t false) (b : S.Nonempty) : S=whole m ℓ t false := by
  obtain ⟨r,i⟩:=b
  exact v.antisymm (altitude l w a u (fun _ g=>(v g).1) (v i) i)

end
end Three.PhasePrime
