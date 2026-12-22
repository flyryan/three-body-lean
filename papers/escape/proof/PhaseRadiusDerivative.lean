import PhaseCompareFinal

/-! At fixed base length its squared length and its radial rate both have zero derivative. -/
namespace Three.PhaseRadius
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseMinimum
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ}


lemma fixed_zero {f : ℝ→ℝ} {z k : ℝ} (a : HasDerivAt f z s)
    (g : ∀ᶠ r in 𝓝 s,f r=k) : z=0 :=
  (a.congr_of_eventuallyEq (show (fun _=>k) =ᶠ[𝓝 s] f from g.mono fun _ i=>i.symm)).unique
    (hasDerivAt_const s k)

lemma radial (c : m.CartesianMotion I p v) (i : s∈I)
    (a : ∀ r∈I, RealPhase.dist (p r).pair t=R) :
    B t (p s).pair ⋆₃ B t (v s).pair=0 := by
  have z:=RealPhase.Data.Radial.derivative c i t
  have k:2*RealPhase.Data.Radial.radial (p s,v s) t=0:=
    fixed_zero (k:=R^2) z (by
      filter_upwards [c.op.mem_nhds i] with x d
      rw [a x d])
  rw [Axial.B,Axial.B,Axial.edge,Axial.edge]
  exact (mul_eq_zero.mp k).resolve_left two_ne_zero

lemma edge_rate {f : ℝ→Triple} {d : Triple} (t : Edge) (a : TripleRate f d s) :
    HasDerivAt (fun u=>B t (f u).pair) (B t d.pair) s := by
  simp only [Axial.B,Axial.edge]
  exact hasDerivAt_pi.mpr (edge_deriv (q:=fun u=>(f u).pair) (hasDerivAt_pi.mp a.pair) t)

lemma product {f g : ℝ→V ℝ} (a : HasDerivAt f x s) (b : HasDerivAt g y s) :
    HasDerivAt (fun u=>f u ⋆₃ g u) (x ⋆₃ g s+f s ⋆₃ y) s := by
  have d (i : Fin 3) := (hasDerivAt_pi.mp a i).mul (hasDerivAt_pi.mp b i)
  convert! ((d 0).add (d 1)).add (d 2) using 1
  simp only [dot3]
  ring

theorem acceleration (c : m.CartesianMotion I p v) (i : s∈I)
    (a : ∀ r∈I, RealPhase.dist (p r).pair t=R) :
    B t (v s).pair ⋆₃ B t (v s).pair+
      B t (p s).pair ⋆₃ B t (m.acceleration (p s)).pair=0 := by
  have f:=product (edge_rate t (c.first s i)) (edge_rate t (c.second s i))
  apply fixed_zero (k:=0) f
  filter_upwards [c.op.mem_nhds i] with x d
  exact radial c d a

end
end Three.PhaseRadius
