module

public import LineSeal.Double
public import LineBasis.Code

@[expose] public section
namespace LineSeal
noncomputable section
open Pair

/-! A homogeneous expansion on a rectangle. The factor M can vanish
at a boundary in the larger rectangle, but is positive for our masses. -/

abbrev Strip := ℕ × List ℕ
abbrev Table := List Strip

def slab (a b : Pair) : List ℕ → Pair
  | [] => 0
  | c::cs => Pair.lit c*b^cs.length+a*slab a b cs

def net (a b v w M : Pair) : Table → Pair
  | [] => 0
  | (k,u)::tail => M^k*slab a b u*w^tail.length+v*net a b v w M tail

def glow (interior : Bool) (u : List ℕ) : Bool :=
  if interior then u.any (fun c=>c>0) else u.headD 0 > 0

def bright (interior : Bool) (t : Table) : Bool := t.any fun p=>glow interior p.2

variable {r e : ℝ} {a b v w M : Pair} {i : Bool}
local notation "R" => Pair.read r e

lemma slab_nn (ha : 0≤R a) (hb : 0<R b) (u : List ℕ) :
    0 ≤ R (slab a b u) := by
  induction u with
  | nil => simp [slab]
  | cons c t ih =>
    rw [slab,read_add,read_mul,read_mul,read_lit,read_pow]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hb.le _))
      (mul_nonneg ha ih)

lemma slab_pos (ha : 0≤R a) (hb : 0<R b) (ex : i=true → 0<R a) {u : List ℕ}
    (h : glow i u) : 0<R (slab a b u) := by
  induction u with
  | nil => cases i <;> simp [glow] at h
  | cons c t ih =>
    rw [slab,read_add,read_mul,read_mul,read_lit,read_pow]
    by_cases j : 0<c
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (Nat.cast_pos.mpr j) (pow_pos hb _))
        (mul_nonneg ha (slab_nn ha hb t))
    have y : i=true ∧ glow i t := by
      cases i <;> simp_all only [glow, Bool.false_eq_true, ite_true, ite_false,
        List.any_cons,List.headD_cons,decide_eq_true_eq, Bool.or_eq_true, false_or,
        true_and]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hb.le _)) (mul_pos (ex y.1) (ih y.2))

lemma net_nn (ha : 0≤R a) (hb : 0<R b) (hv : 0<R v) (hw : 0<R w)
    (hm : 0<R M) (u : Table) : 0 ≤ R (net a b v w M u) := by
  induction u with
  | nil => simp [net]
  | cons c t ih =>
    rcases c with ⟨k,b'⟩
    simp only [net,read_add,read_mul,read_pow]
    exact add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hm.le _) (slab_nn ha hb b'))
      (pow_nonneg hw.le _)) (mul_nonneg hv.le ih)

lemma net_pos (ha : 0≤R a) (hb : 0<R b) (hv : 0<R v) (hw : 0<R w)
    (hm : 0<R M) (ex : i=true → 0<R a) {u : Table}
    (h : bright i u) : 0<R (net a b v w M u) := by
  induction u with
  | nil => simp [bright] at h
  | cons c t ih =>
    rcases c with ⟨k,b'⟩
    simp only [net,read_add,read_mul,read_pow]
    have H : glow i b' = true ∨ bright i t = true := by
      simpa only [bright,List.any_cons,Bool.or_eq_true] using h
    rcases H with l|l
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (mul_pos (pow_pos hm _) (slab_pos ha hb ex l)) (pow_pos hw _))
        (mul_nonneg hv.le (net_nn ha hb hv hw hm t))
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg (pow_nonneg hm.le _) (slab_nn ha hb b')) (pow_nonneg hw.le _))
      (mul_pos hv (ih l))

end

end LineSeal
