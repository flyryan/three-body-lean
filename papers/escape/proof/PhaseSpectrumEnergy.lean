import PhaseAttainFinal

/-! Exactly which energies occur among centered valid candidates in the real zero set? -/
namespace Three.PhaseSpectrum
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseRegion PhaseMinimum PhasePrice 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {u v₀ J C D₀ : ℝ}

def Energy (m : Data) (S : Set Snapshot) (k : ℝ) : Prop :=
  ∃ r : Snapshot, m.Valid r ∧ ordinaryZeros S r ∧ m.energy r.1 r.2=k

def shift (c d h A R : ℝ) : ℝ := h+c/A+d/R-c/|A|-d/|R|

def Attained (j : Bool) (c d J h k : ℝ) :=
  ∃ A R : ℝ, Pay j c d J h A R ∧ shift c d h A R=k

lemma inherent (a : ∃ r∈S,m.Valid r ∧ m.energy r.1 r.2=k) : Energy m S k := by
  obtain ⟨r,i,y,z⟩:=a
  exact ⟨r,y,fun _ b=>b _ i,z⟩

theorem energy_iff (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : Live m h ℓ t j e) :
    Energy m (SpinRates.states m h ℓ t j e) k ↔
      Attained j (core m t) (flank m t) (toll m t j ℓ) h k := by
  constructor
  · rintro ⟨r,y,i,z⟩
    have b:j=false → PhaseAltitude.Direction ℓ e:=by
      rintro rfl
      obtain ⟨r₀,x,_⟩:=a
      exact PhaseAltitude.direction x
    obtain ⟨f,A,R,g⟩:=(PhaseRoots.lifts l b).mp (PhaseLift.necessary l w i)
    exact ⟨A,R,pay l w y f g,(PhasePrice.energy l w y f g).symm.trans z⟩
  rintro ⟨A,R,q,rfl⟩
  obtain ⟨r,i,g,_⟩:=PhaseAttain.realize l w a q
  exact ⟨r,i.1.1,g,i.1.2.1⟩

end
end Three.PhaseSpectrum
