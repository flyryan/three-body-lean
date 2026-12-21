module

public import LineBox.Compute

@[expose] public section
noncomputable section
namespace LineBox
open LineGuard LineSeries LinePath Four Set Filter Topology
open scoped Matrix Classical
variable {μ X : Vec Ball} {m Y : Vec ℝ} {p q : Ball} {x y : ℝ}

def Matches (μ : Vec Ball) (m : Vec ℝ) := ∀ i, Covers (μ i) (m i)

lemma pairedGrid (hp : Covers p x) (hq : Covers q y) :
    Matches (gridBox p q) (sites x y) := by
  intro i
  fin_cases i
  · exact Covers.zero
  · change Covers (count 2) 2
    simpa only [Nat.cast_ofNat] using Covers.nat 2
  · exact hp
  · exact hq

lemma pairedRay (hp : Covers p x) (hq : Covers q y) :
    Matches (rayBox p q) (EqualStep.shape x y) := by
  intro i
  fin_cases i
  · exact Covers.zero
  · exact Covers.zero
  · exact hp
  · exact hq

lemma Covers.sq (hp : Covers p x) : Covers (square p) (x^2) := by
  rw [pow_two]
  exact hp.mul hp

lemma Covers.cub (hp : Covers p x) : Covers (cube p) (x^3) := by
  rw [pow_succ, pow_two]
  exact (hp.mul hp).mul hp

lemma Matches.direct (a : Matches X Y) (h : StrictMono Y) (i j : Label) :
    Covers (directed X i j) |Y j-Y i| := by
  unfold directed
  split
  next e =>
    rw [abs_of_pos (sub_pos.mpr (h e))]
    exact (a j).sub (a i)
  next e =>
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (h.monotone (not_lt.mp e)))]
    exact (a i).sub (a j)

lemma Matches.edge (a : Matches X Y) (h : StrictMono Y) (i j : Label) :
    Covers (edges X i j) (baseEdges Y i j) := by
  unfold edges baseEdges
  split
  next e =>
    subst j
    simp only [sub_self, abs_zero, inv_zero, zero_pow (by decide : 3≠0)]
    exact Covers.zero
  · rw [←one_div]
    exact (Covers.one.div (a.direct h i j)).cub

lemma Matches.inverse (a : Matches X Y) (i j : Label) (e : i≠j) :
    Covers (if i=j then 0 else 1 / square (X j-X i)) ((diff Y i j)^2)⁻¹ := by
  rw [ite_eq_right e,←one_div]
  exact Covers.one.div ((a j).sub (a i)).sq

end LineBox
