import PhaseExampleFinal

/-! Choosing the axial rate along a rational path varies the energy continuously. -/
namespace Three.PhaseBand
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ}


def Band (m : Data) (h : ℝ) (ℓ : V ℝ) (t : Edge) (j : Bool) (e : V ℝ) (S : Set Snapshot) :=
  ∀ᶠ k in 𝓝 h, SpinRates.states m k ℓ t j e ⊆ S

lemma compose {F : ℝ→ℝ→ℝ} (i : LinearAfter (fun s=>W s^2) F) (d : Regular W) :
    Regular (fun s=>F s (W s)) := by
  obtain ⟨x,y,p,q,u⟩:=i
  have a : (fun s=>F s (W s))=fun s=>x s+y s*W s:=funext fun s=>u s _ rfl
  rw [a]
  exact p.add (q.mul d)

theorem vary (l : ℓ≠0) (g : Segment m h t j ℓ f₁ f₂ f₃ f₄) (α : ℝ) :
    ∃ a k : ℝ→ℝ, Regular a ∧ a 1=α ∧ Tendsto k (𝓝 0) (𝓝 h) ∧
      ∀ s, (a s)^2=budget m (k s) t j ℓ (f₁ s) (f₂ s) (f₃ s) (f₄ s) := by
  let b:=fun s=>budget m h t j ℓ (f₁ s) (f₂ s) (f₃ s) (f₄ s)
  let a:=line (Real.sqrt (b 0)) α
  let k:=fun s=>h+(a s^2-b s)*(mu m t j*(ℓ ⋆₃ ℓ)/2)
  have p:Regular a:=path _ _
  have u:Regular k:=(Regular.const _).add ((p.sq.sub g.rule).mul (Regular.const _))
  have b0:0<b 0:=g.surplus
  have init:k 0=h:=by simp only [k,a,PhasePath.start,Real.sq_sqrt b0.le,sub_self,zero_mul,add_zero]
  refine ⟨a,k,p,PhasePath.finish _ _,init ▸ u.cont,fun s=>?_⟩
  have hp:=(coefficient m t j l).ne'
  have r:= (div_mul_cancel₀
      (2*(h+core m t/f₁ s+flank m t/f₃ s-toll m t j ℓ/(width j (f₁ s) (f₂ s))^2) -
        mu m t (!j)*(width j (f₁ s) (f₂ s))^2*(f₄ s)^2) hp)
  dsimp only [k,b,budget]
  rw [eq_div_iff hp]
  linear_combination r

end
end Three.PhaseBand
