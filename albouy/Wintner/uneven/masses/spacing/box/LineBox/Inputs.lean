module

public import LineBox.Bounds

@[expose] public section
noncomputable section
namespace LineBox
open LineGuard LineSeries LinePath Four Set Filter Topology
open scoped Matrix Classical
variable {μ X : Vec Ball} {m Y : Vec ℝ}
  {a b l r t u z : Ball} {A B L R T U Z : ℝ}

lemma gain_ok (n : ℕ) (hn : n<8) :
    Covers (1/count ((n+1+1)*(n+1))) (LineSeries.rate ℝ (n+1)) := by
  unfold LineSeries.rate
  rw [ite_eq_left (show 0<n+1 ∧ n+1≤8 by omega),← one_div]
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using
    Covers.one.div (Covers.nat ((n+1+1)*(n+1)))

lemma drift_ok (h : Covers l L) (n : ℕ) :
    Covers (l*(1-count (((n+1)-1)*(n+1))/count 2)) (shift L (n+1)) := by
  unfold shift
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.add_sub_cancel,
    add_sub_cancel_right] using
    h.mul (Covers.one.sub ((Covers.nat (((n+1)-1)*(n+1))).div (Covers.nat 2)))

lemma slope_ok (n k : ℕ) (hn : n<8) :
    Covers ((0-count (3*(k+1)+2*(n-k)))/count (2*(n+1))) (influence ℝ n k) := by
  unfold influence
  rw [ite_eq_left hn]
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,zero_sub] using
    (Covers.zero.sub (Covers.nat (3*(k+1)+2*(n-k)))).div (Covers.nat (2*(n+1)))

lemma inputs (hm : Matches μ m) (hx : Matches X Y) (ho : StrictMono Y)
    (hl : Covers l L) (hb : Covers b B) (ht : Covers t T) (hr : Covers r R)
    (ha : Covers a A) (hu : Covers u U) (hz : Covers z Z) :
    Paired relation (program μ X l b t r a u z)
      ((template m Y (baseEdges Y) L B T R).change A 1 U Z) 8 := by
  have dh:=pairedRay Covers.one ht
  refine ⟨hx,?_,?_,hm,hx.edge ho,hx.inverse,ha,hz,gain_ok,fun n _=>drift_ok hl n,
    fun n en k _=>slope_ok n k en⟩
  · intro i
    change Covers (b*rayBox 1 t i) (1*(B*EqualStep.shape 1 T i))
    rw [one_mul]
    exact hb.mul (dh i)
  · intro i
    change Covers (u*X i+(r*X i+rayBox 1 t i))
      (U*Y i+1*(R*Y i+EqualStep.shape 1 T i))
    rw [one_mul]
    exact (hu.mul (hx i)).add ((hr.mul (hx i)).add (dh i))

def Rows (v : Table Ball) (w : Table ℝ) :=
  ∀ n k, n≤9 → (k=1 ∨ k=2) → ∀ {a u z A U Z},
    Covers a A → Covers u U → Covers z Z → Covers (v n k a u z) (w n k A U Z)

lemma power_ok (ha : Covers a A) {k : ℕ} (hk : k=1 ∨ k=2) :
    Covers (if k=1 then a else square a) (A^k) := by
  rcases hk with rfl|rfl
  · rw [pow_one]
    exact ha
  · exact ha.sq

end LineBox
