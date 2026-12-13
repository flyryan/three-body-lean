module

public import ThreeBody.SpaceSearchComplete

/-! # A total rational search on the attainable domain -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Search

variable {v : ℝ → Sphere} {a : ℕ → Sphere} {T : ℝ}
  {o : Oracle} {b : Box} {ε : ℚ}

/-- A fallback enumeration keeps the search complete even if its fast proposal
returns entirely unrelated brackets. -/
def unpackRat (n : ℕ) : ℚ :=
  ((n.unpair.1 : ℚ) - (n.unpair.2.unpair.1 : ℚ)) / (n.unpair.2.unpair.2 : ℚ)

def packRat (q : ℚ) : ℕ := Nat.pair q.num.toNat (Nat.pair (-q.num).toNat q.den)

lemma unpack_pack (q : ℚ) : unpackRat (packRat q) = q := by
  simp only [unpackRat,packRat,Nat.unpair_pair]
  have h : (q.num.toNat : ℚ) - ((-q.num).toNat : ℚ) = (q.num : ℚ) := by
    exact_mod_cast (by omega : (q.num.toNat : ℤ) - ↑(-q.num).toNat = q.num)
  rw [h,Rat.num_div_den]

def unbox (n : ℕ) : Box :=
  ⟨unpackRat n.unpair.1.unpair.1, unpackRat n.unpair.1.unpair.2,
    n.unpair.2.unpair.1, n.unpair.2.unpair.2⟩

def index (b : Box) : ℕ := Nat.pair (Nat.pair (packRat b.l) (packRat b.r)) (Nat.pair b.N b.k)

lemma unbox_index (b : Box) : unbox (index b) = b := by
  simp only [unbox,index,Nat.unpair_pair,unpack_pack]

def candidate (o : Oracle) (ε : ℚ) (suggest : ℕ → Box) (n : ℕ) : Box :=
  let b := suggest n
  if check o ε b then b else unbox n

lemma stage_exists (suggest : ℕ → Box) (h : ∃ b, check o ε b = true) :
    ∃ n, check o ε (candidate o ε suggest n) = true := by
  obtain ⟨w,hw⟩ := h
  use index w
  simp only [candidate]
  split
  · assumption
  · rwa [unbox_index]

/-- The stopping index is computed from rational tests alone. The existence
proof justifies termination and is erased during compilation. -/
def stop (o : Oracle) (ε : ℚ) (suggest : ℕ → Box) (h : ∃ b, check o ε b = true) : ℕ :=
  Nat.find (stage_exists suggest h)

def run (o : Oracle) (ε : ℚ) (suggest : ℕ → Box) (h : ∃ b, check o ε b = true) : Box :=
  candidate o ε suggest (stop o ε suggest h)

theorem run_ok (suggest : ℕ → Box) (h : ∃ b, check o ε b = true) :
    check o ε (run o ε suggest h) = true :=
  Nat.find_spec (stage_exists suggest h)

theorem stop_le (suggest : ℕ → Box) (h : ∃ b, check o ε b = true) {n : ℕ}
    (hn : check o ε (suggest n) = true) : stop o ε suggest h ≤ n := by
  apply Nat.find_min' (stage_exists suggest h)
  simp [candidate,hn]

def solve (o : Oracle) (ε : ℚ) (suggest : ℕ → Box) (H : Accurate o a T)
    (D : DiskData v a) (hε : 0 < ε) (hr : ∃ u, |u| < 1 ∧ stamp (v u) = T) : Box :=
  run o ε suggest ((range_iff H D hε).mpr hr)

theorem solve_ok (suggest : ℕ → Box) (H : Accurate o a T)
    (D : DiskData v a) (hε : 0 < ε) (hr : ∃ u, |u| < 1 ∧ stamp (v u) = T) :
    check o ε (solve o ε suggest H D hε hr) = true :=
  run_ok _ _

end Search

end ThreeBody.Space
