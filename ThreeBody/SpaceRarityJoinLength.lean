module

public import ThreeBody.SpaceRarityJoinBudget

/-! # A blockwise lower bound for the common modulus -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace TestZero.Dataset

variable {D : Dataset} {a b c i j k : ℕ} {l m n : List ℕ}

/-- The overlap of two blocks can be bounded using their products,
without forming the least common multiple of the entire table. -/
def pile (D : Dataset) : List ℕ → ℕ
  | [] => 1
  | x::xs => (D.modulus x).natAbs * D.pile xs

def Overlap (D : Dataset) (l m : List ℕ) (bits : ℕ) : Prop :=
  let g := Nat.gcd (D.pile l) (D.pile m)
  0 < g ∧ g ≤ 2^bits

lemma pile_append (D : Dataset) (l m : List ℕ) :
    D.pile (l++m) = D.pile l * D.pile m := by
  induction l with
  | nil => simp [pile]
  | cons x xs h => simp only [List.cons_append, pile, h, Nat.mul_assoc]

lemma joint_append (D : Dataset) (l m : List ℕ) :
    D.joint (l++m) = Nat.lcm (D.joint l) (D.joint m) := by
  induction l with
  | nil => simp [joint]
  | cons x xs h => simp only [List.cons_append, joint, h, Nat.lcm_assoc]

lemma joint_pile (D : Dataset) (l : List ℕ) : D.joint l ∣ D.pile l := by
  induction l with
  | nil => exact dvd_refl 1
  | cons x xs h =>
    rw [joint, pile]
    exact Nat.lcm_dvd (dvd_mul_right _ _) (h.trans (dvd_mul_left _ _))

lemma Overlap.swap (h : D.Overlap l m a) : D.Overlap m l a := by
  unfold Overlap at h ⊢
  rwa [Nat.gcd_comm]

lemma Overlap.add (h : D.Overlap l m a) (g : D.Overlap l n b) :
    D.Overlap l (m++n) (a+b) := by
  unfold Overlap
  rw [pile_append]
  have hv := Nat.mul_pos h.1 g.1
  have hd := Nat.gcd_mul_right_dvd_mul_gcd (D.pile l) (D.pile m) (D.pile n)
  refine ⟨Nat.pos_of_dvd_of_pos hd hv, ?_⟩
  rw [pow_add]
  exact (Nat.le_of_dvd hv hd).trans (Nat.mul_le_mul h.2 g.2)

lemma Overlap.combine (h : D.Overlap l m a) (g : D.Overlap n m b) :
    D.Overlap (l++n) m (a+b) := (h.swap.add g.swap).swap

lemma append_bits (h : D.Overlap l m a) (hl : 2^i ≤ D.joint l) (hm : 2^j ≤ D.joint m)
    (hcost : a+k ≤ i+j) : 2^k ≤ D.joint (l++m) := by
  have hd := (Nat.gcd_dvd_gcd_of_dvd_left _ (D.joint_pile l)).trans
    (Nat.gcd_dvd_gcd_of_dvd_right _ (D.joint_pile m))
  rw [joint_append]
  apply (Nat.mul_le_mul_left_iff (show 0 < 2^a by positivity)).mp
  have eq := Nat.gcd_mul_lcm (D.joint l) (D.joint m)
  calc
    2^a * 2^k = 2^(a+k) := (pow_add _ _ _).symm
    _ ≤ 2^(i+j) := Nat.pow_le_pow_right (by decide) hcost
    _ = 2^i * 2^j := pow_add _ _ _
    _ ≤ D.joint l * D.joint m := Nat.mul_le_mul hl hm
    _ = _ := eq.symm
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.le_of_dvd h.1 hd).trans h.2)

theorem log_ok {a b : ℕ} (h : 2^a ≤ D.joint l) (hcost : b<a) :
    b < (D.joint l).log2 :=
  hcost.trans_le ((Nat.le_log2 (lt_of_lt_of_le (by positivity) h).ne').mpr h)

end TestZero.Dataset

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
