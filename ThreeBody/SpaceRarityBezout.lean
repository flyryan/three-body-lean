module

public import ThreeBody.SpaceRarityStrip

/-! # Verifying univariate witnesses after rational reduction -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Place
namespace Strip

abbrev Witness := Row × Row

/-- The moving branch has no affine solution. For the stationary branch
the checked Bézout identity forces t = 0 in the residue field. -/
def debit : Branch → Row
  | .tilt => [-1]
  | .still => [0,-1]

def rowTest (b : Branch) (p : ℕ) (A B : Rows) (j : ℕ) (w : Witness) : Bool :=
  check p (plus (plus (prod w.1 (slice j A)) (prod w.2 (slice j B))) (debit b))

def verify (b : Branch) (p : ℕ) (A B : Rows) (ws : List Witness) : Bool :=
  (List.range p).all fun j => rowTest b p A B j (ws.getD j ([],[]))

variable {b : Branch} {p : ℕ} {K : Type} [Field K] [CharP K p] {A B : Rows}

theorem rowTest_ok {j : ℕ} {w : Witness} (h : rowTest b p A B j w)
    (t : K) (ha : surface t (j:K) A=0) (hb : surface t (j:K) B=0) :
    b=.still ∧ t=0 := by
  unfold rowTest at h
  have hz := check_ok h t
  rw [evaluate_plus,evaluate_plus,evaluate_prod,evaluate_prod,
    evaluate_slice,evaluate_slice,ha,hb,mul_zero,mul_zero,zero_add,zero_add] at hz
  cases b with
  | tilt => simp [debit,evaluate] at hz
  | still => simpa [debit,evaluate] using hz

theorem verify_ok {ws : List Witness} (h : verify b p A B ws=true)
    {k : K} (ha : ∀ t r : K, surface t r A=norm k 1 t r 1)
    (hb : ∀ t r : K, surface t r B=aux b k 1 t r 1)
    (j : ℕ) (hj : j<p) (t : K) (hm : Meets b k 1 t (j:K) 1) :
    b=.still ∧ t=0 := by
  have hw := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  exact rowTest_ok hw t ((ha _ _).trans hm.1) ((hb _ _).trans hm.2)

end Strip
end Place

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
