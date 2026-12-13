module

public import ThreeBody.SpaceSearchSlice

/-! # Assemble a proof-only oracle from independently rounded finite tables -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Search

variable {v : ℝ → Sphere} {a : ℕ → Sphere} {T : ℝ}
  {o : Oracle} {b : Box} {ε : ℚ}
variable {M : Masses} {m : Weights} {p : Packet} {n k j d : ℕ}
  {s : ℕ → Prefix} {u : Prefix}

/-- The first order whose precision is at least k. -/
def bitsOrder (k : ℕ) : ℕ := (k+7-32)/8

lemma bitsOrder_bits (n : ℕ) : bitsOrder (bits n) = n := by
  unfold bitsOrder bits
  omega

lemma bits_enough (k : ℕ) : k ≤ bits (bitsOrder k) := by
  unfold bitsOrder bits
  omega

lemma noise_decreases {i j : ℕ} (h : i ≤ j) : (noise j:ℝ) ≤ (noise i:ℝ) := by
  simp only [noise,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

/-- Used only in completeness proofs. A request outside the visible slice
is answered from a sufficiently long table. The executable search never
calls this function. -/
def assembled (s : ℕ → Prefix) : Oracle where
  time k := (s (bitsOrder k)).time
  coeff k j := (s (max (bitsOrder k) (j+1))).atRow j

theorem Supply.accurate (hs : Supply s a T) : Accurate (assembled s) a T where
  time k := (hs (bitsOrder k)).time.trans (noise_decreases (bits_enough k))
  coeff k j i := by
    let d := max (bitsOrder k) (j+1)
    have hj : j < d := Nat.lt_of_succ_le (le_max_right (bitsOrder k) (j+1))
    have hk : k ≤ bits d := by
      have he := bits_enough k
      unfold bits at *
      unfold d
      omega
    exact ((hs d).coeff j hj i).trans (noise_decreases hk)

lemma assembled_slice (s : ℕ → Prefix) (n : ℕ) :
    Agrees (s n).localData (assembled s) n (bits n) where
  time := by simp only [Prefix.localData,assembled,bitsOrder_bits]
  rows j hj := by
    simp only [Prefix.localData,assembled,bitsOrder_bits,max_eq_left (Nat.succ_le_of_lt hj)]

theorem supply_stage (s : ℕ → Prefix) (ε : ℚ) (j : ℕ) :
    stage (s (stageOrder j)).localData ε j = stage (assembled s) ε j :=
  (assembled_slice s _).stage_eq ε

lemma supply_at_stage (s : ℕ → Prefix) (ε : ℚ) (j : ℕ) :
    let b := stage (assembled s) ε j
    Agrees (s (stageOrder j)).localData (assembled s) b.N b.k := by
  dsimp only
  rw [(stage_order _ _ _).1,(stage_order _ _ _).2]
  exact assembled_slice _ _

lemma Supply.good_stage (hs : Supply s a T) (o : Oracle) (ε : ℚ) (j : ℕ) :
    let b := stage o ε j
    (s (stageOrder j)).Good a T b.N b.k := by
  dsimp only
  rw [(stage_order _ _ _).1,(stage_order _ _ _).2]
  exact hs _

end Search

end ThreeBody.Space
