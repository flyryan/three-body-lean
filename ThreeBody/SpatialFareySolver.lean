module

public import ThreeBody.SpatialFareySearch

/-! # An optimal measurement rule with a quadratic bound on the number of tests -/
@[expose] public section
open Set
namespace ThreeBody.Space
namespace Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
variable {D n m k l : ℕ} {q p : ℚ} {G ε y d a b c : ℝ} {M : Masses}


/-- The certificate and the offsets visited in the binary searches. -/
def solve (D : ℕ) : Box × List ℕ := Box.run D (width D) start

def classify (D : ℕ) (p : ℚ) : ℕ := (solve D).1.read p

theorem work (D : ℕ) : (solve D).2.length≤2*(D.log2+1)^2 := by
  refine (Box.run_bound _ _ _).trans ?_
  unfold width
  exact le_of_eq (by ring)

theorem ready (hd : 0<D) (h : Diagram d a b c) :
    Box.Ready D d (solve D).1 := by
  obtain ⟨hz,hg⟩ := initial h hd
  apply Box.run_ok h hz hg
  simpa only [start,mul_one,width] using (Nat.lt_log2_self (n:=D))

/-- The sharp cost counts binary places of absolute accuracy. -/
theorem sharp (hd : 0<D) (hg : 0<G) :
    Possible G D (1/(2:ℝ)^n) ↔ (solve D).1.bits≤n := by
  obtain ⟨_,_,_,_,i⟩ := diagram
  exact (ready hd i).cost i hg

theorem measurement (hd : 0<D) (hM : Input G q M) (hq : q.den≤D)
    (hn : (solve D).1.bits≤n) (hp : |p-q|≤1/(2:ℚ)^n) :
    price M (classify D p) := by
  obtain ⟨_,_,_,_,i⟩ := diagram
  exact (ready hd i).read_ok i hM hq hn hp

theorem cap (hd : 0<D) (hn : D≤2^n) : (solve D).1.bits≤2*n+2 := by
  obtain ⟨_,_,_,_,i⟩ := diagram
  exact (ready hd i).upper hn

theorem exact (hd : 0<D) (hM : Input G q M) (hq : q.den≤D) :
    price M (classify D q) :=
  measurement hd hM hq le_rfl (by rw [sub_self,abs_zero]; positivity)

end Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
end ThreeBody.Space
