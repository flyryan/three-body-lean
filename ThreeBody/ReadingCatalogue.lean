module

public import ThreeBody.ReadingTransfer
public import ThreeBody.ReadingDeck0
public import ThreeBody.ReadingDeck1
public import ThreeBody.ReadingDeck2
public import ThreeBody.ReadingDeck3
public import ThreeBody.ReadingDeck4
public import ThreeBody.ReadingDeck5
public import ThreeBody.ReadingDeck6
public import ThreeBody.ReadingDeck7
public import ThreeBody.ReadingDeck8
public import ThreeBody.ReadingDeck9
public import ThreeBody.ReadingDeck10
public import ThreeBody.ReadingDeck11
public import ThreeBody.ReadingDeck12

/-! # Checking every way to omit two of the fourteen readings -/
@[expose] public section
noncomputable section
namespace ThreeBody.Recovery.Stored

def deck (u v : Slot) : Inverse :=
  ![deck0,deck1,deck2,deck3,deck4,deck5,deck6,deck7,deck8,deck9,deck10,deck11,deck12,fun _ => ⟨0,[]⟩] u v.val

theorem checked (u v : Slot) (h : u<v) : both readings u.val v.val (deck u v) = true := by
  fin_cases u
  · exact checked0 v h
  · exact checked1 v h
  · exact checked2 v h
  · exact checked3 v h
  · exact checked4 v h
  · exact checked5 v h
  · exact checked6 v h
  · exact checked7 v h
  · exact checked8 v h
  · exact checked9 v h
  · exact checked10 v h
  · exact checked11 v h
  · exact checked12 v h
  · exact (Nat.not_lt_of_le (Nat.le_of_lt_succ v.isLt) h).elim

theorem omissions {J : Selection} (hj : J.card = 12) :
    ∃ u v : Slot, u < v ∧ Covered J u.val v.val := by
  have ht : (Finset.univ \ J).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hj]
  obtain ⟨u,v,hn,he⟩ := Finset.card_eq_two.mp ht
  have hc : Covered J u.val v.val := by
    intro j h
    have hm : j ∈ Finset.univ \ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩
    simpa [he,Fin.val_inj] using hm
  rcases lt_or_gt_of_ne hn with h|h
  · exact ⟨u,v,h,hc⟩
  · exact ⟨v,u,h,fun j h' => (hc j h').symm⟩

variable {F : State → Report}

theorem all_small (h : Model readings (2^25) F) :
    AllSelections F (1/2^25) 71000 := by
  intro J hj
  obtain ⟨u,v,hu,hv⟩ := omissions hj
  have hw := (Bool.and_eq_true_iff.mp (checked u v hu)).1
  simpa only [Int.cast_pow,Int.cast_ofNat] using
    certificate dimensions.1 dimensions.2.1 (by decide) (by decide) hw hv h

theorem all_large (h : Model readings (2^24) F) :
    AllSelections F (1/2^24) 200000 := by
  intro J hj
  obtain ⟨u,v,hu,hv⟩ := omissions hj
  have hw := (Bool.and_eq_true_iff.mp (checked u v hu)).2
  simpa only [Int.cast_pow,Int.cast_ofNat] using
    certificate dimensions.1 dimensions.2.1 (by decide) (by decide) hw hv h

theorem robust (h : Model readings (2^25) F) {ε : ℝ} (he : 0 ≤ ε) {x z : State}
    (hx : x ∈ domain (1/2^25)) (hz : z ∈ domain (1/2^25)) {Y : Report}
    (ha : compatible (F x) Y 1 ε) (hb : compatible (F z) Y 1 ε) :
    ‖x-z‖ ≤ 142000 * ε :=
  small_box (all_small h) he hx hz ha hb

end ThreeBody.Recovery.Stored
