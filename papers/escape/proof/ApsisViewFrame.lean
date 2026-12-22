import ApsisSheetFinal

/-! A physical collection of nonzero-spin Kepler states in fixed relative coordinates. -/
namespace Three.ApsisView
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler ApsisEnergy Filter Topology ApsisSheet
variable {m : Data} {t h k R a d u : ℝ} {I : Set ℝ} {p v : ℝ→Triple} {s : ℝ}
  {ℓ H A B X Y U W N L : V ℝ} {r b : Snapshot} {S T : Set Snapshot}


def side (a : ℝ) (B X : V ℝ) := a • X + B ×₃ X

def position (a : ℝ) (B X : V ℝ) := pack X (side a B X)

def state (m : Data) (a : ℝ) (B X U : V ℝ) : Snapshot :=
  (m.body (position a B X),m.body (position a B U))

def read (k : ℝ) (H : V ℝ) (r : Snapshot) :=
  recorded k H (x r.1.pair) (x r.2.pair)

structure Frame (m : Data) (k : ℝ) (H : V ℝ) (a : ℝ) (B : V ℝ) (S : Set Snapshot) : Prop where
  attractive : 0<k
  moving : H≠0
  physical : ∀ r∈S,m.Valid r
  momentum : ∀ r∈S,x r.1.pair ×₃ x r.2.pair=H
  recovers : ∀ r∈S,state m a B (x r.1.pair) (x r.2.pair)=r
  covers : ∀ X U : V ℝ,X ×₃ U=H → state m a B X U∈S
  complete : ∀ r∈S,∀ b,b∈hull m r ↔ b∈S ∧ read k H b=read k H r

lemma state_pos (m : Data) (a : ℝ) (B X U : V ℝ) :
    (state m a B X U).1.pair=position a B X:=m.body_pair _

lemma state_vel (m : Data) (a : ℝ) (B X U : V ℝ) :
    (state m a B X U).2.pair=position a B U:=m.body_pair _

def at_sign (m : Data) (k : ℝ) (H : V ℝ) (a : ℝ) (B A N : V ℝ) :=
  state m a B (place k H A N) (ApsisMove.speed k H A N)

variable (f : Frame m k H a B S)

include f

lemma member (p : ApsisSheet.unit H N) (z : denom k A N≠0) : at_sign m k H a B A N∈S :=
  f.covers _ _ (ApsisSheet.prod f.moving p z)

lemma measured (u : H ⋆₃ A=0) (p : ApsisSheet.unit H N) (z : denom k A N≠0) :
    read k H (at_sign m k H a B A N)=if 0<denom k A N then A else A+(2*k) • N := by
  rw [read,at_sign,state_pos,state_vel]
  exact ApsisSheet.read f.moving u p z

lemma recover (i : r∈S) :
    let N:=ray (x r.1.pair)
    let A:=read k H r
    ApsisSheet.unit H N ∧ H ⋆₃ A=0 ∧ 0<denom k A N ∧ at_sign m k H a B A N=r := by
  have b:=f.momentum _ i
  obtain ⟨v,d,e⟩:=ApsisSheet.inverse f.moving b k
  refine ⟨ApsisSheet.valid f.moving b,ApsisSheet.rel f.moving b k,v,?_⟩
  dsimp only [at_sign,read]
  rw [d,e]
  exact f.recovers _ i

end
end Three.ApsisView
