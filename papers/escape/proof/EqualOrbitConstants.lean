import EqualOrbitKepler

/-! The physical target is specified by the oriented plane and the ordinary Kepler readings. -/
namespace Three.EqualOrbit
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Ruler LineKepler
variable {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


structure Target (m : Data) (r b : Snapshot) : Prop where
  valid : m.Valid b
  lengths : ∀ e j, RealPhase.dist b.1.pair e=RealPhase.dist b.1.pair j
  orient : EqualFrame.Fixed (EqualFrame.axisAt r) b
  spin : moment b=moment r
  lenz : eccentric (strength m) b=eccentric (strength m) r
  speed : energy (strength m) b=energy (strength m) r

theorem necessary [CharZero E] (w : Ruler.At m h ℓ (hull m r) φ)
    (q : m.Valid r) (a : IsoSample.Equal (hull m r)) (i : b∈hull m r) : Target m r b := by
  obtain ⟨D,d,f⟩:=w.flow (persistent m r)
  have o:=dynamics w a d f
  have h₀:=o.constant
  have g:=o.kept_vector
  have e:=o.kept_energy
  rw [←eccentric_eval] at g
  rw [←mass_eval] at e
  refine ⟨i.1,a _ i,EqualFrame.directions w q a i,?_,?_,?_⟩
  · rw [←read_H i.1,←read_H q]
    exact funext fun l => LineKepler.constant w q i f (LineKepler.H l) (congrFun h₀ l)
  · rw [←read_A i.1,←read_A q]
    exact funext fun l => LineKepler.constant w q i f (A _ l) (congrFun g l)
  rw [←read_E i.1,←read_E q]
  exact LineKepler.constant w q i f _ e

theorem measured (w : Ruler.At m h ℓ S φ) (u : ∀ z∈S,Target m r z)
    (j : Target m r b) : Images φ (strength m) b := by
  constructor
  · exact vector_at w _ _ fun z i => (read_H (u z i).valid).trans
      ((u z i).spin.trans j.spin.symm)
  · exact vector_at w _ _ fun z i => (read_A (u z i).valid _).trans
      ((u z i).lenz.trans j.lenz.symm)
  exact scalar_at w _ _ fun z i => (read_E (u z i).valid _).trans
    ((u z i).speed.trans j.speed.symm)

end
end Three.EqualOrbit
