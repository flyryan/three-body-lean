module

public import ThreeBody.SpatialTransferInteger

/-! # Recovering the least order from a measurement of the smaller share -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Transfer
open Rarity.Arc
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}

lemma exists_price (M : Masses) : ∃ l, price M l := by
  classical
  have he : ∃ n, Suffices M n := ⟨20,suffices_of_twenty M le_rfl⟩
  exact ⟨Nat.find he,fun m => ⟨fun h => Nat.find_min' he h,fun h => Suffices.raise (Nat.find_spec he) h⟩⟩

/-- The reading y is the smaller lighter mass divided by n, with absolute error at most e. -/
def Reads (G q : ℝ) (n : ℕ) (e : ℝ) : Prop :=
  ∃ d : ℝ → ℕ, ∀ j M y, Integers G q n j M → |y-part n j|≤e → price M (d y)

lemma round (hn : 0<n) (he : e<1/(2*(n:ℝ))) (hy : |y-part n j|≤e) :
    ⌊(n:ℝ)*y+1/2⌋₊=j := by
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  obtain ⟨hu,hv⟩ := abs_lt.mp (hy.trans_lt he)
  unfold part at hu hv
  field_simp at hu hv
  have h₁ : (j:ℝ)≤(n:ℝ)*y+1/2 := by linarith only [hu,hv]
  rw [Nat.floor_eq_iff ((Nat.cast_nonneg _).trans h₁)]
  constructor <;> linarith only [hu,hv]

/-- The separation upper bound needs no restrictions on the mass ratio. -/
theorem reads_small (hn : 0<n) (he : e<1/(2*(n:ℝ))) : Reads G q n e := by
  classical
  let f (j : ℕ) : ℕ := if h : ∃ M, Integers G q n j M then
      (exists_price h.choose).choose else 16
  refine ⟨fun y => f ⌊(n:ℝ)*y+1/2⌋₊,?_⟩
  intro j M y hm hy
  have hd : ∃ M, Integers G q n j M := ⟨M,hm⟩
  dsimp
  rw [round hn he hy]
  unfold f
  rw [dite_eq_left hd,hm.unique hd.choose_spec]
  exact (exists_price _).choose_spec

end Transfer
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
