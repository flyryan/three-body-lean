import EqualFrameRecord

/-! The scaled normal is a phase-ring observation, including the radial limit. -/
namespace Three.EqualFrame
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Axial Ruler
variable {E : Type} [Field E] {X Y U W : V E} {D : E → E} {φ : Phase →+* E}
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}


def lift : V Phase := (2*invVar .x^2) • (x position ×₃ y position)
def axisAt (r : Snapshot) := normal (x r.1.pair) (y r.1.pair)

lemma image (φ : Phase →+* E) : φ ∘ lift=normal (A φ) (B₂ φ) := by
  rw [lift,smap,map_mul,map_ofNat,map_pow,Fibre.inverse,map_cross,normal,norm,div_eq_mul_inv,inv_pow]

lemma xa (v : m.Valid r) : A (observe (relative r))=x r.1.pair := LineKepler.read_X v
lemma ya (v : m.Valid r) : B₂ (observe (relative r))=y r.1.pair :=
  funext fun i=>congrFun (read_q v) (.inr i)
lemma pa (v : m.Valid r) : P (observe (relative r))=x r.2.pair := LineKepler.read_U v
lemma wa (v : m.Valid r) : Q (observe (relative r))=y r.2.pair :=
  funext fun i=>congrFun (read_v v) (.inr i)

lemma read (v : m.Valid r) : observe (relative r) ∘ lift=axisAt r := by
  rw [image,xa v,ya v,axisAt]

lemma move (f : ∀ z,D (φ z)=φ (m.derivative z)) :
    D ∘ A φ=P φ ∧ D ∘ B₂ φ=Q φ := by
  constructor
  · funext i
    change D (φ (position (.inl i)))=φ (velocity (.inl i))
    rw [f,position,m.Dq];rfl
  funext i
  change D (φ (position (.inr i)))=φ (velocity (.inr i))
  rw [f,position,m.Dq];rfl

lemma fixed [CharZero E] (g : IsoEqual.Record φ)
    (d : Law D) (f : ∀ z,D (φ z)=φ (m.derivative z)) :
    D ∘ (φ ∘ lift)=0 ∧
    (φ ∘ lift) ×₃ A φ=A φ+B₂ φ+B₂ φ ∧
    (φ ∘ lift) ×₃ P φ=P φ+Q φ+Q φ := by
  have u:=of_record g
  obtain ⟨a,b⟩:=move f
  rw [image]
  exact ⟨u.still d a b,u.factor,u.speed d a b⟩

end
end Three.EqualFrame
