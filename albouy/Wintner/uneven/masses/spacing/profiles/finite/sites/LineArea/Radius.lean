module

public import LineArea.Path

@[expose] public section
namespace LineArea
noncomputable section
open scoped Matrix Classical
open LineJet Finset


variable {ι : Type} {a : Axis ι} {s : ι → Data} {x : ι → Positions} {n k : ℕ}

structure Inputs (a : Axis ι) (s : ι → Data) : Prop where
  scale : Grade a 0 0 (fun i=>(s i).a)
  pitch : Grade a 1 0 (fun i=>(s i).pitch)
  slope : Grade a 0 0 (fun i=>(s i).slope)
  wide : Grade a 0 0 (fun i=>(s i).wide)
  high : Grade a 2 0 (fun i=>(s i).high)
  rate : Grade a 1 0 (fun i=>(s i).rate)
  moment : ∀ i j k, Grade a (1+j+3*k) (cost i)
    (fun z=>(s z).obs i (fun r d=>r^j*d^k))

def Kept (a : Axis ι) (x : ι → Positions) (n : ℕ) :=
  ∀ c k, k≤n → ∀ i, Grade a k (shiftCost c+cost i) (fun z=>x z c k i)

lemma Kept.linear (h : Kept a x n) (c : Slot) (q : k≤n) :
    Edge a k (shiftCost c) (fun z=>lin (x z c k)) :=
  Edge.line (v:=fun z=>x z c k) (h c k q)

lemma Kept.square (h : Kept a x n) (c : Slot) (q : k≤n) :
    Edge a k (shiftCost c+shiftCost c) (fun z r d=>normTerm (x z c) r d k) := by
  unfold normTerm
  apply Edge.sum
  intro j hj
  rw [mem_range] at hj
  exact ((h.linear c (k:=j) (by omega)).mul (h.linear c (k:=k-j) (by omega))).move (by omega)

lemma Kept.radius (h : Kept a x n) (b : Inputs a s) (q : k≤n) :
    Edge a k 0 (fun z r d=>normSq (s z) (x z) r d k) := by
  have l:=h.square .first q
  have m:=b.wide.flat.mul (h.square .second q)
  have u:=b.high.flat.mul (h.square .third q)
  exact (l.add (m.move (by simp [shiftCost]))).add (u.move (by simp [shiftCost];omega))

lemma Kept.factor (h : Kept a x n) (b : Inputs a s) (q : k≤n) :
    Edge a k 0 (fun z=>factorAt (s z) (x z) k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      exact (Grade.const a 1 (le_refl 0)).flat.congr fun _ _ _=>by rw [factorAt]
    | succ k =>
      have e (z : ι) (r d : ℝ) : factorAt (s z) (x z) (k+1) r d =
          ∑ j∈range (k+1),Strait.weight k j*
          (normSq (s z) (x z) r d (j+1)*factorAt (s z) (x z) (k-j) r d) := by
        rw [factorAt]
      simp only [show ∀ z, factorAt (s z) (x z) (k+1)=_ from
        fun z => funext fun r=>funext (e z r)]
      apply Edge.sum
      intro j l
      rw [mem_range] at l
      exact (((h.radius b (k:=j+1) (by omega)).mul
        (ih (k-j) (by omega) (by omega))).scale _).move (by omega)

lemma Kept.pull (h : Kept a x n) (b : Inputs a s) (c : Slot) :
    Edge a n (shiftCost c) (fun z=>loadTerm (s z) (x z) n c) := by
  unfold loadTerm
  apply Edge.sum
  intro j hj
  rw [mem_range] at hj
  exact ((h.factor b (k:=j) (by omega)).mul
    (h.linear c (k:=n-j) (by omega))).move (by omega)

end

end LineArea
