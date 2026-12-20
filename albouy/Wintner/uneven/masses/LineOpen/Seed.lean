module

public import LineOpen.Forces

@[expose] public section
noncomputable section
namespace LineOpen
open RealPatch Four LineGuard Set Filter Topology
open scoped Matrix Classical
variable {α : Type} {W : Window α}
variable {X T Y : α→Vec ℝ} {x t y : Vec ℝ} {m : α→Vec ℝ} {μ : Vec ℝ}
  {l : α→ℝ}

open LineSeries

/- Evaluate the polynomial recurrence first in the ring of all real
functions on the input family. Projection at any argument recovers
exactly the individual recurrence. -/
def liftSeed (d : α→Seed ℝ) : Seed (α→ℝ) where
  X i a := (d a).X i
  U i a := (d a).U i
  V i a := (d a).V i
  μ i a := (d a).μ i
  cube i j a := (d a).cube i j
  sq i j a := (d a).sq i j
  a i := (d i).a
  w i := (d i).w
  gain n a := (d a).gain n
  drift n a := (d a).drift n
  slope n k a := (d a).slope n k

lemma realization (d : α→Seed ℝ) (n : ℕ) (a : α) :
    output (liftSeed d) n a=output (d a) n :=
  map_output (liftSeed d) (Pi.evalRingHom _ a) n

variable {n : ℕ} {d : α→Seed ℝ} {D : Seed ℝ}
  {A B C E : α→ℝ} {a b c e : ℝ}

lemma transmit (h : Paired (bridge W) (liftSeed d) D n) :
    W.sends (fun i=>output (d i) n) (output D n) := by
  have y : W.sends (output (liftSeed d) n) (output D n) := h.row (Nat.sub_le _ _)
  exact y.congr (Eventually.of_forall (realization d n))

lemma varied (h : Paired (bridge W) (liftSeed d) D n) (p : W.sends A a)
    (q : W.sends E e) (r : W.sends B b) (s : W.sends C c) :
    Paired (bridge W)
      (liftSeed (fun i=>(d i).change (A i) (E i) (B i) (C i))) (D.change a e b c) n where
  X := h.X
  U i := (bridge W).times q (h.U i)
  V i := (bridge W).plus ((bridge W).times r (h.X i)) ((bridge W).times q (h.V i))
  μ := h.μ
  cube := h.cube
  sq := h.sq
  a := p
  w := s
  gain := h.gain
  drift := h.drift
  slope := h.slope

lemma gains (W : Window α) (n : ℕ) :
    W.sends (fun _=>LineSeries.rate ℝ n) (LineSeries.rate ℝ n) := by
  unfold LineSeries.rate
  by_cases h : 0<n ∧ n≤8
  · simp only [ite_eq_left h]
    exact (((W.nat n).add W.one).mul (W.nat n)).inv
  · simp only [ite_eq_right h];exact W.zero

lemma influences (W : Window α) (n k : ℕ) :
    W.sends (fun _=>influence ℝ n k) (influence ℝ n k) := by
  unfold influence
  by_cases h : n<8
  · simp only [ite_eq_left h]
    exact (((num W 3).mul ((W.nat k).add W.one)).add ((num W 2).mul
      (W.nat (n-k)))).neg.div ((num W 2).mul ((W.nat n).add W.one))
  · simp only [ite_eq_right h];exact W.zero

lemma pairing {c' : ℝ} (z : Vals W X x) (k : Edges W X x) (r : Vals W m μ)
    (c : W.sends l b) (s : W.sends A a) (j : W.sends B e) (q : W.sends E c') (n : ℕ) :
    Paired (bridge W)
      (liftSeed (fun i=>template (m i) (X i) (baseEdges (X i)) (l i) (A i) (B i) (E i)))
      (template μ x (baseEdges x) b a e c') n := by
  have u := Vals.shape W.one j
  refine ⟨z,Vals.smul s u,(Vals.smul q z).add u,r,k,?_,W.zero,W.zero,
    fun i _=>gains W (i+1),?_,fun n _ k _=>influences W n k⟩
  · exact fun i j _=>(((z j).sub (z i)).pow 2).inv
  · intro i _
    have h := W.nat (i+1)
    exact c.mul (W.one.sub (((h.sub W.one).mul h).div (num W 2)))

end LineOpen
