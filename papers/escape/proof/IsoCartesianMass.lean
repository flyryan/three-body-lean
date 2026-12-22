import IsoTurnFinal

/-! The base order, mass fractions and nonzero factors for every labeling. -/
namespace Three.IsoCartesian
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Axial IsoSample
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {t : Edge} {F : E → E} {r : Snapshot}


def ends (m : Data) (t : Edge) := IsoJets.first m t+IsoJets.second m t
def delta (m : Data) (t : Edge) := (IsoJets.first m t-IsoJets.second m t)/ends m t
def core (m : Data) (t : Edge) := m.G*ends m t
def massRatio (m : Data) (t : Edge) := apex m t/ends m t

lemma first_pos (m : Data) (t) : 0<IsoJets.first m t := by
  unfold IsoJets.first twin
  split <;> exact Axial.positive m _

lemma second_pos (m : Data) (t) : 0<IsoJets.second m t := by
  unfold IsoJets.second twin
  split <;> exact Axial.positive m _

lemma ends_pos (m : Data) (t) : 0<ends m t := add_pos (first_pos m t) (second_pos m t)

lemma core_pos (m : Data) (t) : 0<core m t := mul_pos m.hG (ends_pos m t)

lemma ratio_pos (m : Data) (t) : 0<massRatio m t :=
  div_pos (Axial.positive m _) (ends_pos m t)

lemma distinct (n : twin m t≠Jacobi.opposite m (Axial.right t)) : delta m t≠0 := by
  apply div_ne_zero _ (ends_pos m t).ne'
  apply sub_ne_zero.mpr
  unfold IsoJets.first IsoJets.second
  split <;> first | exact n | exact Ne.symm n

lemma difference (m : Data) (t) : 1-delta m t^2≠0 := by
  have e:=(ends_pos m t).ne'
  have g:=mul_pos (first_pos m t) (second_pos m t)
  intro h
  rw [delta] at h
  field_simp [e] at h
  unfold ends at h
  nlinarith

end
end Three.IsoCartesian
