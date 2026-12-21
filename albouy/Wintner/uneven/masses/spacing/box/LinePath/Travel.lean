module

public import LinePath.Rescale

@[expose] public section
noncomputable section
namespace LinePath
open LineGuard LineSeries Four Set Filter Topology
open scoped Matrix Classical

variable {t : ℝ} {q r : Tape ℝ} {n k : ℕ} {E E' : Mesh ℝ} {d : Seed ℝ}

lemma Through.pull (h : Through t q r n)
    (v : ∀ k, k≤n+1 → ∀ i j, E' k i j=t^k*E k i j) (m : Vec ℝ) (c : Col) (i : Label) :
    LineSeries.pull m E' (r.body c) (n+1) i=
    t^(n+1)*weight t c*LineSeries.pull m E (q.body c) (n+1) i := by
  rw [LineSeries.pull,LineSeries.pull,plus_univ,plus_univ,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  split
  · rw [mul_zero]
  rw [mul_left_comm _ (m j)]
  congr 1
  rw [sum_range,sum_range,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have a : k≤n+1:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [v k a,h.diff c (Nat.sub_le ..)]
  conv_rhs => rw [show t^(n+1)=t^k*t^(n+1-k) by rw [←pow_add,Nat.add_sub_of_le a]]
  ring

lemma Through.step (h : Through t q r n) (t0 : t≠0) (d : Seed ℝ) :
    Through t (advance d n q) (advance (dilate d t) n r) (n+1) := by
  have b : ∀ k, k≤n+1 → ∀ i j, (advance (dilate d t) n r).edge k i j=
      t^k*(advance d n q).edge k i j := by
    intro k a i j
    simp only [advance,grow]
    split
    next u=>exact h.edge _ u _ _
    next u=>
      have e : k=n+1:=by omega
      subst k
      exact h.edge_step t0 d i j
  refine ⟨?_,b⟩
  intro c k a i
  change grow (r.body c) (n+1)
    (updateBody (dilate d t) (advance (dilate d t) n r).edge (r.body c) (n+1)) k i=
    _*grow (q.body c) (n+1) (updateBody d (advance d n q).edge (q.body c) (n+1)) k i
  unfold grow
  split
  next u=>exact h.col c k u i
  next u=>
    have e : k=n+1+1:=by omega
    subst k
    rw [updateBody,updateBody]
    rw [show (dilate d t).μ=d.μ from rfl,h.pull b,h.pull b,h.col c (n+1) le_rfl,pow_succ]
    simp only [dilate]
    ring

lemma stages (t0 : t≠0) (n : ℕ) (d : Seed ℝ) :
    Through t (run d n) (run (dilate d t) n) n := by
  induction n with
  | zero=>exact first t0 d
  | succ n ih=>exact ih.step t0 d

end LinePath
