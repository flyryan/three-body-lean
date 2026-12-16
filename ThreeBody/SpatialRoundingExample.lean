module

public import ThreeBody.SpatialRoundingProfile

/-! # A six-place loss of information in readings of the heavy mass -/
@[expose] public section
open Set
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
namespace Grid
open Rarity.Cut Rarity.Cut.Farey
variable {a b c d i j k n m D : ℕ} {q p l r u v : ℚ} {x y ε G : ℝ} {M : Masses}

set_option maxHeartbeats 3600000
set_option maxRecDepth 6000

lemma restrict (h : Success G D j) (hd : n≤D) : Success G n j := by
  obtain ⟨F,hF⟩ := h
  exact ⟨F,fun hM hq => hF hM (hq.trans hd)⟩

def narrow : Box := ⟨73122194,1297223,67462145,1196811⟩
def wide : Box := ⟨140584339,2494034,67462145,1196811⟩

lemma lower_check : narrow.check 1297223=true ∧ profile narrow=(34,41) := by
  decide +kernel

lemma upper_check : wide.check 3690844=true ∧ profile wide=(34,41) := by
  decide +kernel

theorem six (hg : 0<G) (hl : 1297223≤D) (hr : D≤3690844) :
    Success G D (2^n) ↔ n=34 ∨ 41≤n := by
  obtain ⟨_,_,_,_,h⟩ := diagram
  have lo := exact_set (n:=n) h (Box.checked h lower_check.1) hg
  have hi := exact_set (n:=n) h (Box.checked h upper_check.1) hg
  rw [lower_check.2] at lo
  rw [upper_check.2] at hi
  exact ⟨fun ht => lo.mp (restrict ht hl),fun ht => restrict (hi.mpr ht) hr⟩

lemma sample_check : profile million=(34,36) ∧ profile hundred=(9,11) := by
  decide +kernel

theorem at_million (hg : 0<G) :
    Success G 1000000 (2^n) ↔ n=34 ∨ 36≤n := by
  obtain ⟨_,_,_,_,h⟩ := diagram
  have hi := exact_set (n:=n) h (Box.checked h million_check.1) hg
  rw [sample_check.1] at hi
  exact hi

theorem at_hundred (hg : 0<G) :
    Success G 100 (2^n) ↔ n=9 ∨ 11≤n := by
  obtain ⟨_,_,_,_,h⟩ := diagram
  have hi := exact_set (n:=n) h (Box.checked h hundred_check.1) hg
  rw [sample_check.2] at hi
  exact hi

end Grid
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
