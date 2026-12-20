import LineKeplerDynamics

/-! The three readings agree at every point of the minimal invariant family. -/
namespace Three.LineKepler
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Umbilic Ruler Axial LineShape
variable {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {h t k : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot}


structure Same (m : Data) (t : ℝ) (r b : Snapshot) : Prop where
  valid : m.Valid b
  shape : Alike m b t
  spin : moment b=moment r
  lenz : eccentric (μ m t) b=eccentric (μ m t) r
  speed : energy (μ m t) b=energy (μ m t) r

lemma constant (w : Ruler.At m h ℓ (hull m r) φ) (q : m.Valid r) (i : b∈hull m r)
    (f : ∀ z, D (φ z)=φ (m.derivative z)) (z : Phase) (e : D (φ z)=0) :
    observe (relative b) z=observe (relative r) z := by
  apply LineOrbit.constant q i
  rw [←equations q,←w.vanishes,←f,e]

theorem readings [CharZero E] (w : Ruler.At m h ℓ (hull m r) φ)
    (q : m.Valid r) (i : b∈hull m r) (u : ∀ z∈hull m r, Alike m z t) :
    Same m t r b := by
  obtain ⟨D,d,f⟩ := w.flow (persistent m r)
  have a := dynamics w ((u r (seed q)).central q) u d f
  have H₀ := a.constant
  have A₀ := a.kept_vector
  have E₀ := a.kept_energy
  rw [←eccentric_eval] at A₀
  rw [←mass_eval] at E₀
  refine ⟨i.1,u b i,?_,?_,?_⟩
  · rw [←read_H i.1,←read_H q]
    exact funext fun l => constant w q i f (H l) (congrFun H₀ l)
  · rw [←read_A i.1,←read_A q]
    exact funext fun l => constant w q i f (A _ l) (congrFun A₀ l)
  rw [←read_E i.1,←read_E q]
  exact constant w q i f _ E₀

end
end Three.LineKepler
