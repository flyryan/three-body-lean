import EqualFrameFinal

/-! Every equilateral motion gives the same first-edge Kepler law at all three mass choices. -/
namespace Three.EqualOrbit
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Ruler LineKepler
variable {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


def strength (m : Data) := m.G*(m.m₁+m.m₂+m.m₃)

lemma positive (m : Data) : 0<strength m :=
  mul_pos m.hG (add_pos (add_pos m.h₁ m.h₂) m.h₃)

lemma roots (w : Ruler.At m h ℓ S φ) (a : IsoSample.Equal S) (e j : Edge) :
    φ (rootVar e)=φ (rootVar j) :=
  (IsoCartesian.read w.valid w.kernel e j).mpr fun _ i=>a _ i e j

set_option maxHeartbeats 600000 in
lemma forces (w : Ruler.At m h ℓ S φ) (a : IsoSample.Equal S) :
    φ ∘ (m.derivative ∘ LineKepler.U)=φ ∘ radialForce (strength m) := by
  have n : IsoEqual.Same φ invVar := by
    intro e j
    rw [Fibre.inverse,Fibre.inverse,roots w a e j]
  have b : φ (IsoEqual.omega m)=φ (-sc (strength m)*invVar .x^3) := by
    rw [IsoEqual.omega,strength,map_mul sc,map_add sc,map_add sc,neg_mul]
  have g:=IsoEqual.along m n .x
  rw [b] at g
  rw [radialForce,smap]
  exact g

theorem dynamics (w : Ruler.At m h ℓ S φ) (a : IsoSample.Equal S)
    (d : Law D) (f : ∀ z, D (φ z)=φ (m.derivative z)) :
    Hodograph.Motion D (φ (sc (strength m))) (φ R) (φ ∘ N) (φ ∘ LineKepler.U) (φ ∘ LineKepler.H) := by
  refine ⟨d,by rw [f,m.dsc,map_zero],(map_ne_zero (φ.comp sc)).mpr (positive m).ne',
    size_ne φ,normalized φ,?_,?_,?_⟩
  · rw [original,LineKepler.H,map_cross]
  · rw [original]
    exact (EqualFrame.move f).1
  have g : D ∘ φ ∘ LineKepler.U=φ ∘ (m.derivative ∘ LineKepler.U) := funext fun _ => f _
  rw [g,forces w a,radialForce,smap,map_mul,map_neg,map_pow,Fibre.inverse,←original φ,
    smul_smul]
  congr 1
  unfold LineKepler.R
  have z := Place.radius φ .x
  field_simp

end
end Three.EqualOrbit
