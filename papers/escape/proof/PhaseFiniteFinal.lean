import PhaseFiniteLength

/-! Only three base lengths can compensate for the wrong energy at the midpoint. -/
namespace Three.PhaseFinite
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseMinimum
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ}


def options (m : Data) (t : Edge) : Set ℝ :=
  {2*core m t,2*flank m t,2*PhasePotential.sum m t}

lemma sign_choices {a b c d r : ℝ} (u : 0<r)
    (p : r=|a|) (q : r=|b|)
    (z : k=h+c/a+d/b-c/|a|-d/|b|) (v : k≠h) :
    r*(h-k) ∈ ({2*c,2*d,2*(c+d)} : Set ℝ) := by
  have x : a=r ∨ a= -r:=sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [p,sq_abs])
  have y : b=r ∨ b= -r:=sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [q,sq_abs])
  rw [←p,←q] at z
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  rcases x with x|x <;> rcases y with y|y <;> rw [x,y] at z
  · exact False.elim (v (by linarith only [z]))
  · right; left; field_simp at z; linarith only [z]
  · left; field_simp at z; linarith only [z]
  · right; right; field_simp at z; linarith only [z]

lemma match_cost (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (z : k≠h) (a : r∈SpinRates.states m k ℓ t true e) (n : ¬Active t r)
    (x : ordinaryZeros (SpinRates.states m h ℓ t true e) r) :
    RealPhase.dist r.1.pair t * (h-k) ∈ options m t := by
  obtain ⟨g,A,R,b⟩:=(PhaseRoots.lifts l (by simp)).mp (PhaseLift.necessary l w x)
  have q:=PhasePrice.sizes b
  have f:=(PhasePotential.fixed_iff _ _).mpr (not_ne_iff.mp (not_or.mp n).1)
  exact sign_choices (base_pos (Axial.base_ne a.1.1 t)) q.1 (f.trans q.2)
    (a.1.2.1.symm.trans (PhasePrice.energy l w a.1.1 g b)) z

theorem different (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (c : m.CartesianMotion I p v) (i : s∈I) (z : k≠h)
    (a : ∀ b∈arc I p v,b∈SpinRates.states m k ℓ t true e ∧ ¬Active t b ∧
      ordinaryZeros (SpinRates.states m h ℓ t true e) b) :
    k=PhaseMinimum.threshold m t ℓ := by
  have b:=a (p s,v s) (holds i)
  have y : (options m t).Finite := by unfold options; exact Set.finite_singleton _ |>.insert _ |>.insert _
  apply circle l w c i b.1 b.2.1 (y.image (fun X=>X/(h-k)))
  intro r o
  obtain ⟨d,n,x⟩:=a r o
  exact ⟨_,match_cost l w z d n x,mul_div_cancel_right₀ _ (sub_ne_zero.mpr (Ne.symm z))⟩

end
end Three.PhaseFinite
