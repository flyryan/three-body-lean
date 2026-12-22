import PhaseFiniteSelect

/-! A finite list of possible base lengths becomes one length on a connected ordinary arc. -/
namespace Three.PhaseFinite
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseMinimum
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ}


theorem constant {U : Set ℝ} (p : (cartEquations S).IsPrime) (d : U.Finite)
    (g : ∀ r∈S,RealPhase.dist r.1.pair t∈U) :
    ∃ R, ∀ r∈S,RealPhase.dist r.1.pair t=R := by
  let T:=fun x:ℝ=>{b:Snapshot | RealPhase.dist b.1.pair t=x}
  obtain ⟨x,_,z⟩:=choose d p T (fun r b=>⟨_,g r b,rfl⟩)
  refine ⟨|x|,fun r i=>?_⟩
  have e:ordinaryZeros (T x) r:=fun _ f=>z f r i
  have y : baseSquare t r-x^2=0 :=
    ((base_poly t).sub (Poly.const (x^2))).transfer e (by
      intro b u
      change RealPhase.dist b.1.pair t=x at u
      rw [baseSquare,←base_sq,u,sub_self])
  rw [←sq_eq_sq₀ (d_nn _ _) (abs_nonneg _),sq_abs,base_sq]
  exact sub_eq_zero.mp y

set_option maxHeartbeats 700000 in
theorem circle {U : Set ℝ} (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (c : m.CartesianMotion I p v) (i : s∈I)
    (d : (p s,v s)∈SpinRates.states m k ℓ t true e) (n : ¬Active t (p s,v s))
    (f : U.Finite) (a : ∀ b∈arc I p v,RealPhase.dist b.1.pair t∈U) :
    k=PhaseMinimum.threshold m t ℓ := by
  obtain ⟨R,g⟩:=constant (t:=t) (S:=arc I p v) (arc_prime c i) f a
  exact PhaseRadius.circle (e:=e) l w c i d n (R:=R) (fun a h=>g (p a,v a) (holds h))

end
end Three.PhaseFinite
