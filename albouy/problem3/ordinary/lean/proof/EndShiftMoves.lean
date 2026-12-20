import EndShiftTransfer

/-! Finite chains of end changes preserve every common-clock identity. -/
namespace Three.EndShift
noncomputable section
open RealPhase RealPhase.Data Sampled MvPolynomial Filter Topology Set LogShear Real
variable {n : ℕ} {I J : Set ℝ} {p v q w : ℝ → Triple} {s t b σ : ℝ} {m : Data} {c : Fin n → ℝ} {f g u h : ℝ → ℝ} {r z : Snapshot}

def move (m : Data) (r z : Snapshot) : Prop :=
  ∃ (σ b : ℝ) (I J : Set ℝ) (p v q w : ℝ → Triple), σ≠0 ∧
    m.CartesianMotion I p v ∧ ray σ I ∧ m.CartesianMotion J q w ∧ ray σ J ∧
    (p 0,v 0)=r ∧ (q 0,w 0)=z ∧ series σ b p v q w

def reachable (m : Data) (r : Snapshot) : Set Snapshot :=
  {z | Relation.EqvGen (move m) r z}

lemma move.valid (e : move m r z) : m.Valid r ∧ m.Valid z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,a,x,k,y,rfl,rfl,_⟩ := e
  exact ⟨⟨a.apart _ x.zero,a.center _ x.zero,a.velocity _ x.zero⟩,
    ⟨k.apart _ y.zero,k.center _ y.zero,k.velocity _ y.zero⟩⟩

lemma regular (a : z∈reachable m r) (k : m.Valid r) : m.Valid z := by
  change Relation.EqvGen (move m) r z at a
  suffices m.Valid r ↔ m.Valid z from this.mp k
  clear k
  induction a with
  | rel _ _ u => exact iff_of_true u.valid.1 u.valid.2
  | refl => rfl
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

lemma common (a : z∈reachable m r) (k : ∀ i, 0<c i) (P : Sampled.Poly n) :
    holds m c P r ↔ holds m c P z := by
  change Relation.EqvGen (move m) r z at a
  induction a with
  | rel _ _ u =>
    obtain ⟨_,_,_,_,_,_,_,_,d,w,x,l,y,rfl,rfl,e⟩ := u
    exact ⟨goes d w x l y e k,goes d l y w x e.reverse k⟩
  | refl => rfl
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

lemma sharing (m : Data) (r : Snapshot) : Clocks.share m (reachable m r) :=
  fun _ _ k _ f _ i h _ j => (common j k f).mp ((common i k f).mpr h)

end
end Three.EndShift
