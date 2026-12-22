import PhaseResolveShapes

/-! The remaining axial rate enters only through its square, with a strictly positive coefficient. -/
namespace Three.PhaseResolve
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ}

def budget (m : Data) (h : ℝ) (t : Edge) (j : Bool) (ℓ : V ℝ) (A D R β : ℝ) :=
  let g:=(width j A D)^2
  (2*(h+core m t/A+flank m t/R-toll m t j ℓ/g) - mu m t (!j)*g*β^2)/
    (mu m t j*(ℓ ⋆₃ ℓ))

lemma coefficient (m : Data) (t : Edge) (j : Bool) (l : ℓ≠0) :
    0<mu m t j*(ℓ ⋆₃ ℓ) := mul_pos (PhaseKinetic.positive _ _ _) (Umbilic.pos l)

lemma budget_iff (l : ℓ≠0) (d : Basis j ℓ e X Y) (n : width j A D≠0)
    (a : r.2.pair=(rate m t j ℓ (width j A D • Y) α β).pair) :
    speed m t j r-h=core m t/A+flank m t/R ↔ α^2=budget m h t j ℓ A D R β := by
  have u:=smul_ne_zero n (SpinTurn.unit_ne d.2.1)
  have p:ℓ ⋆₃ (width j A D • Y)=0:=by rw [dot_mul,d.2.2.1,mul_zero]
  have v:=drift_sq m t j u p
  dsimp only at v
  rw [speed,a,PhaseRates.along,PhaseRates.around,expansion]
  rw [v,extra,unit_sq d.2.1]
  simp only [budget]
  rw [eq_div_iff (coefficient m t j l).ne']
  constructor
  · intro k
    linear_combination 2*k
  intro k
  linear_combination (1/2)*k

end
end Three.PhaseResolve
