import PhaseAnnexEuler

/-! At nonpositive energy the midpoint loci are themselves globally algebraic. -/
namespace Three.PhaseAnnex
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseRim
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ} {T : Set Snapshot}


def law (m : Data) (t : Edge) (k : ℝ) (r : Snapshot) :=
  (speed m t true r-k)^2*baseSquare t r-(PhasePotential.sum m t)^2

lemma poly (m : Data) (t : Edge) (k : ℝ) : PhaseLift.Poly (law m t k) :=
  ((((speed_poly m t true).sub (Poly.const k)).sq).mul (base_poly t)).sub
    (Poly.const ((PhasePotential.sum m t)^2))

lemma criterion (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (u : r∈whole m ℓ t true) (b : ¬Active t r) (s : k≤0) :
    law m t k r=0 ↔ r∈PhaseCompass.level m t ℓ k := by
  have p:=base_pos (Axial.base_ne u.1 t)
  have y:=PhasePrice.member l w u.1 u.2 rfl
  have a:=PhaseRadius.total l w y b
  have o:0≤speed m t true r:=by
    rw [PhaseRadius.kinetic w b]
    exact div_nonneg (mul_nonneg (Axial.positive _ _).le (RealPhase.sq_nonneg _)) (by norm_num)
  rw [law,baseSquare,←base_sq,sub_eq_zero,←mul_pow,sq_eq_sq₀ (mul_nonneg (sub_nonneg.mpr (s.trans o)) p.le)
    (sum_pos _ _).le,←eq_div_iff p.ne']
  constructor
  · intro z
    have q:m.energy r.1 r.2=k:=by linarith only [z,a]
    exact ((identify w 0).mpr ⟨PhaseSpread.rebearing (PhasePrice.member l w u.1 u.2 q) _,b⟩)
  intro d
  have f:m.energy r.1 r.2=k:=d.1.2.1
  linarith only [a,f]

theorem polynomial (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t)) (s : k≤0) :
    LineComplete.polynomial m (PhaseCompass.level m t ℓ k) := by
  have f:PhaseCompass.level m t ℓ k ⊆ whole m ℓ t true :=
    fun _ z=>PhaseWhole.subset l w ((identify w 0).mp z).1
  apply (PhaseWhole.equations (m:=m) (fun _ i=>(f i).1)).mpr
  intro r v x
  have a:r∈whole m ℓ t true:=⟨v,PhaseWhole.retained (fun _ p=>x _ (fun _ g=>p _ (f g)))⟩
  have b:¬Active t r:=PhaseSelect.inactive_zero (fun _ p=>x _ (fun _ g=>p _ (inactive g)))
  exact (criterion l w a b s).mp ((poly m t k).transfer x
    (fun _ g=>(criterion l w (f g) (inactive g) s).mpr g))

end
end Three.PhaseAnnex
