module

public import LineSeries.Parity

@[expose] public section
noncomputable section
namespace LineSeries
open LineGuard Four
open scoped Matrix Classical
variable {R S : Type} {m n k : ℕ} {i j : Four.Label}

open Finset

variable [CommRing R]
variable {d : Seed R} {p q : Tape R} {c : Col}

namespace Parity
variable (pr : Parity d q n)
include pr

lemma force (i : Label) (c : Col) (h : (n+2)%2=offset c) :
    d.a ∣ pull d.μ (advance d n q).edge (q.body c) (n+1) i := by
  rw [pull,plus_univ]
  apply Finset.dvd_sum
  intro j _
  split
  · exact dvd_zero _
  rw [sum_range]
  apply dvd_mul_of_dvd_right
  apply Finset.dvd_sum
  intro k hk
  rw [mem_range] at hk
  by_cases g : k%2=1
  · exact dvd_mul_of_dvd_left (pr.edge_next (by omega) g i j) _
  · exact dvd_mul_of_dvd_right (pr.part c i j (by omega) (by omega)) _

lemma next (c : Col) :
    Dense d.a c (n+2) (updateBody d (advance d n q).edge (q.body c) (n+1)) := by
  have b (i : Label) :
      d.a ∣ updateBody d (advance d n q).edge (q.body c) (n+1) i :=
    dvd_mul_of_dvd_left (dvd_mul_right ..) _
  refine ⟨fun _=>b,fun _=>b,fun _ e i=>?_⟩
  rw [sq,updateBody]
  have f:=pr.force i c e
  have g:=pr.force 0 c e
  have t:=(pr.body c (n+1) le_rfl).2.1 (by omega) i
  exact mul_dvd_mul (dvd_mul_right ..)
    (dvd_add (dvd_sub f g) (dvd_mul_of_dvd_right t _))

lemma grow_all : Parity d (advance d n q) (n+1) := by
  refine ⟨?_,fun _ hk g=>pr.edge_next hk g⟩
  intro c k hk
  change Dense _ _ _ (grow (q.body c) (n+1) (updateBody d (advance d n q).edge
    (q.body c) (n+1)) k)
  unfold grow
  split
  next h => exact pr.body _ _ h
  next => rw [show k=n+2 by omega]; exact pr.next c

end Parity

lemma full_parity (h : d.U=0) (n : ℕ) : Parity d (run d n) n := by
  induction n with
  | zero => exact parity_start h
  | succ n ih => exact ih.grow_all

end LineSeries
