module

public import ThreeBody.SpatialFareyReports

/-! # When a measurement interval suffices without any denominator bound -/
@[expose] public section
open Set
namespace ThreeBody.Space
namespace Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
variable {D n m k l : ℕ} {q p : ℚ} {G ε y d a b c : ℝ} {M : Masses}


def decideInterval (p e : ℚ) : Option ℕ :=
  if quick (p-e)=18 then some 18
  else if quick (p+e)=18 then none else some 16

variable {e : ℚ}

lemma interval_eq (h : Diagram d a b c) (p e : ℚ) :
    decideInterval p e =
      if d<((p-e:ℚ):ℝ) then some 18
      else if d<((p+e:ℚ):ℝ) then none else some 16 := by
  simp only [decideInterval,←test h]

theorem correct (hM : Input G q M) (hx : |p-q|≤e)
    (ha : decideInterval p e=some n) : price M n := by
  obtain ⟨d,a,b,c,h⟩ := diagram
  rw [interval_eq h] at ha
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  have hy := h.rational hM.shape.1 hM.shape.2
  split at ha
  · rename_i hh
    have he : p-e ≤ q := by linarith only [hr]
    obtain rfl : 18=n := Option.some.inj ha
    exact hy.2.mpr (hh.trans_le (Rat.cast_le.mpr he))
  split at ha
  · contradiction
  rename_i hh
  obtain rfl : 16=n := Option.some.inj ha
  have he : q ≤ p+e := by linarith only [hl]
  exact hy.1.mpr ((((Rat.cast_le (K:=ℝ)).mpr he).trans
    (le_of_not_gt hh)).lt_of_ne (h.irrational q).1.symm)

def Fits (G : ℝ) (p e : ℚ) (n : ℕ) : Prop :=
  ∃ q M, Input G q M ∧ |p-q|≤e ∧ price M n

theorem undecided (hg : 0<G) :
    decideInterval p e=none ↔ Fits G p e 16 ∧ Fits G p e 18 := by
  obtain ⟨d,a,b,c,h⟩ := diagram
  constructor
  · intro ha
    rw [interval_eq h] at ha
    split at ha
    · contradiction
    rename_i hl
    split at ha
    case isFalse => contradiction
    rename_i hr
    let u := max (59/100:ℚ) (p-e)
    have hd : 59/100<d := by linarith only [h.order.1]
    have hu : (u:ℝ)<d := by
      simp only [u,Rat.cast_max,Rat.cast_div,Rat.cast_ofNat,max_lt_iff]
      exact ⟨hd,(le_of_not_gt hl).lt_of_ne (h.irrational _).1.symm⟩
    have hi : u≤p+e := (Rat.cast_le (K:=ℝ)).mp (hu.trans hr).le
    have hj : p-e≤u := le_max_right _ _
    have hf : 59/100≤(u:ℝ) := by
      have hw : 59/100≤u := le_max_left _ _
      simpa using (Rat.cast_le (K:=ℝ)).mpr hw
    obtain ⟨M,hM⟩ := input_exists hg hf
    obtain ⟨N,hN⟩ := input_exists hg (hd.trans hr).le
    refine ⟨⟨u,M,hM,?_,(h.rational hM.shape.1 hM.shape.2).1.mpr hu⟩,
      ⟨p+e,N,hN,?_,(hN.exact h).mpr hr⟩⟩ <;> rw [abs_le] <;>
      constructor <;> linarith only [hi,hj]
  rintro ⟨⟨u,M,hM,he,ha⟩,⟨v,N,hN,hf,hb⟩⟩
  cases hh : decideInterval p e with
  | none => rfl
  | some n =>
    have hu := unique_order ha (correct hM he hh)
    have hv := unique_order hb (correct hN hf hh)
    omega

end Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
end ThreeBody.Space
