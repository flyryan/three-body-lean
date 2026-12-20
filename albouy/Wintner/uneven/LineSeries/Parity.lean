module

public import LineSeries.Vanish

@[expose] public section
noncomputable section
namespace LineSeries
open LineGuard Four
open scoped Matrix Classical
variable {R S : Type} {m n k : ℕ} {i j : Four.Label}

open Finset

variable [CommRing R]
variable {d : Seed R} {p q : Tape R} {c : Col}

variable {t : ℕ}
def offset : Col → ℕ
  | .long => 0
  | .side | .top => 1

def Dense (z : R) (c : Col) (n : ℕ) (U : Vec R) :=
  (2≤n → ∀ i, z ∣ U i) ∧
    (n%2≠offset c → ∀ i, z ∣ U i) ∧
    (2≤n → n%2=offset c → ∀ i, z^2 ∣ U i)

structure Parity (d : Seed R) (q : Tape R) (n : ℕ) : Prop where
  body : ∀ c k, k≤n+1 → Dense d.a c k (q.body c k)
  edge : ∀ k, k≤n → k%2=1 → ∀ i j, d.a ∣ q.edge k i j

lemma parity_start (h : d.U=0) : Parity d (start d) 0 := by
  constructor
  · intro c k hk
    interval_cases k <;> cases c <;> simp [start,grow,initial,speed,offset,Dense,h]
  · intro k hk t
    omega

namespace Parity
variable (pr : Parity d q n)
include pr

lemma part (c : Col) (i j : Label) (h : t≤n+1) (w : t%2≠offset c) :
    d.a ∣ diff (q.body c t) i j :=
  dvd_sub ((pr.body c t h).2.1 w j) ((pr.body c t h).2.1 w i)

lemma square (c : Col) (i j : Label) (h : t≤n+1) (w : t%2=1) :
    d.a ∣ sqRow (q.body c) i j t := by
  rw [sqRow,sum_range]
  apply Finset.dvd_sum
  intro k hk
  rw [mem_range] at hk
  by_cases e : k%2≠offset c
  · exact dvd_mul_of_dvd_left (pr.part c i j (by omega) e) _
  · exact dvd_mul_of_dvd_right (pr.part c i j (by omega) (by omega)) _

lemma push_edge (hi : (n+1)%2=1) (i j : Label) : d.a ∣ updateEdge d q n i j := by
  rw [updateEdge]
  split
  · exact dvd_zero _
  rw [sum_range]
  apply dvd_mul_of_dvd_right
  apply Finset.dvd_sum
  intro k hk
  rw [mem_range] at hk
  apply dvd_mul_of_dvd_right
  by_cases e : (n-k)%2=1
  · exact dvd_mul_of_dvd_right (pr.edge _ (by omega) e i j) _
  have f (c) := pr.square c i j (show k+1≤n+1 by omega) (by omega)
  exact dvd_mul_of_dvd_left
    (dvd_add (dvd_add (f .long) (f .side)) (dvd_mul_of_dvd_right (f .top) d.w)) _

lemma edge_next (h : k≤n+1) (e : k%2=1) (i j : Label) :
    d.a ∣ (advance d n q).edge k i j := by
  simp only [advance,grow]
  split
  next g => exact pr.edge k g e i j
  next => exact pr.push_edge (by omega) i j

end Parity

end LineSeries
