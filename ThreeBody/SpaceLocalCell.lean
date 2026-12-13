module

public import ThreeBody.SpaceLocalProduct
public import ThreeBody.SpaceArithMap

/-! # Integer input cells and finite derivative budgets -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Local
open Arithmetic
variable {M : Masses} {e t s x y z : ℝ} {k n m r j : ℕ}

structure Cell where
  mid : ℤ
  rad : ℕ
  deriving Repr, DecidableEq

def Member (k : ℕ) (a : Cell) (x : ℝ) := |unit k * x - a.mid| ≤ a.rad

def cell (k : ℕ) (q : ℚ) : Cell := ⟨⌊q*2^k⌋,1⟩
def Cell.jet (a : Cell) : Jet := ⟨[a.mid],a.rad⟩
def Jet.endCell (m : ℕ) (a : Jet) : Cell := ⟨a.p.sum,a.rad * 2^m⟩

lemma member_cell (k : ℕ) (q : ℚ) : Member k (cell k q) q := by
  simpa only [Member,cell,Nat.cast_one] using floor_literal q k

variable {C : Config} {a b : Jet} {i : Cell} {p : Params Cell} {v : Sphere}

lemma Member.jet (hx : x ∈ Icc (0:ℝ) 1) (h : Member C.bits i y) :
    Inside C x i.jet y := by
  simp only [Inside,Cell.jet,ev,mul_zero,add_zero]
  exact h.trans (le_mul_of_one_le_right (by positivity) (weight_bounds _ hx).1)

lemma end_cell (h : Inside C 1 a y) : Member C.bits (a.endCell C.growth) y := by
  simpa only [Member,Jet.endCell,Inside,ev_last,weight,one_add_one_eq_two,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using h

theorem maps_params (hx : x ∈ Icc (0:ℝ) 1)
    (hp : Represents (Member C.bits) p M e t) :
    Represents (Inside C x) (mapParams Cell.jet p) M e t :=
  ⟨hp.inv₁.jet hx,hp.inv₂.jet hx,hp.inv₃.jet hx,
    hp.c₁.jet hx,hp.c₂.jet hx,hp.c₃.jet hx,hp.energy.jet hx,hp.delta.jet hx⟩

/-- This checks only the input. The input radius and any deliberate
change of center must fit strictly inside the proposed envelope. -/
def fits (i : Cell) (a : Jet) := decide ((i.mid - a.p.headD 0).natAbs + i.rad < a.rad)

lemma fits_ok (hi : Member C.bits i y) (h : fits i a = true) :
    |unit C.bits * y - ev a.p 0| < a.rad := by
  rw [ev_first]
  have he := of_decide_eq_true h
  have hc : ((i.mid - a.p.headD 0).natAbs:ℝ) + i.rad < a.rad := by exact_mod_cast he
  rw [cast_abs,Int.cast_sub,add_comm] at hc
  exact (abs_sub_le _ (i.mid:ℝ) _).trans_lt ((add_le_add hi le_rfl).trans_lt hc)

/-- a encloses one coordinate. b encloses the corresponding component
of the scaled vector field, evaluated on the whole moving enclosure. -/
def defect (a b : Jet) := cost (minus b.p (derivative a.p)) + b.rad

def passes (m : ℕ) (a b : Jet) := decide (2 * defect a b ≤ m * a.rad)

theorem passes_ok (hx : x ∈ Icc (0:ℝ) 1) (hb : Inside C x b y)
    (hp : passes C.growth a b = true) :
    2 * |unit C.bits * y - ev (derivative a.p) x| ≤
      (C.growth:ℝ) * a.rad * weight C.growth x := by
  let d : Jet := ⟨derivative a.p,0⟩
  have hd : Inside C x d (ev (derivative a.p) x / unit C.bits) := by
    simp only [Inside,d,mul_div_cancel₀ _ (unit_pos _).ne',sub_self,abs_zero,Nat.cast_zero,zero_mul,
      le_refl]
  have hh := jet_bound hx (hb.difference hd)
  rw [mul_sub,mul_div_cancel₀ _ (unit_pos _).ne'] at hh
  change _ ≤ ((cost (minus b.p (derivative a.p)) + (b.rad+0) : ℕ):ℝ) * _ at hh
  rw [Nat.add_zero] at hh
  have h : (2:ℝ) * defect a b ≤ (C.growth:ℝ) * a.rad := by
    exact_mod_cast of_decide_eq_true hp
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans
    (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right h (zero_le_one.trans (weight_bounds _ hx).1))

end Local

end ThreeBody.Space
