import IsoJetsFinal

/-! Equal edge lengths, equal radial rates and equal relative speed lengths at a single snapshot. -/
namespace Three.IsoEqual
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial IsoJets
variable {R : Type} [CommRing R] {φ : Phase →+* R} {m : Data} {h : ℝ} {r q : Snapshot}
  {S : Set Snapshot} {e f : Edge} {n : ℕ} {ℓ : V ℝ}


def length (e : Edge) := B e position ⋆₃ B e position
def rate (e : Edge) := B e position ⋆₃ B e velocity
def speed (e : Edge) := B e velocity ⋆₃ B e velocity

def Same (φ : Phase →+* R) (a : Edge → Phase) := ∀ e f, φ (a e)=φ (a f)

structure Record (φ : Phase →+* R) : Prop where
  distances : Same φ length
  rates : Same φ rate
  speeds : Same φ speed

def test (r : Snapshot) :=
  (∀ e f,RealPhase.dist r.1.pair e=RealPhase.dist r.1.pair f) ∧
  (∀ e f,Radial.radial r e=Radial.radial r f) ∧
  ∀ e f,RealPhase.dist r.2.pair e=RealPhase.dist r.2.pair f

lemma square (t : Edge) : length t=rootVar t^2 := by
  rw [sq,root_square,←position_edge]
  rfl

lemma measured (v : m.Valid r) :
    Record (observe (relative r)) ↔ test r := by
  let d:=observe (relative r)
  have line (q) (t) : d ∘ B t q=B t (d ∘ q) := Axial.hom _ t false _
  have l (e) : d (length e)=RealPhase.dist r.1.pair e^2 := by
    rw [square,map_pow,Jacobi.root_value v]
  have b (e) : d (rate e)=Radial.radial r e := by
    rw [rate,map_dot,line,line,read_q v,read_v v,Radial.radial,B,B,Axial.edge,Axial.edge]
  have c (e) : d (speed e)=RealPhase.dist r.2.pair e^2 := by
    rw [speed,map_dot,line,read_v v,Axial.length]
    rfl
  have same (p : Point) (e f) : RealPhase.dist p e^2=RealPhase.dist p f^2 ↔
      RealPhase.dist p e=RealPhase.dist p f :=
    sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  change Record d ↔ _
  constructor
  · rintro ⟨x,y,z⟩
    simp only [Same,l,b,c,same] at x y z
    exact ⟨x,y,z⟩
  rintro ⟨x,y,z⟩
  constructor <;> simp only [Same,l,b,c,same] <;> assumption

end
end Three.IsoEqual
