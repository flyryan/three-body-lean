module

public import LineArea.Radius

@[expose] public section
namespace LineArea
noncomputable section
open scoped Matrix Classical
open LineJet Finset


variable {ι : Type} {a : Axis ι} {s : ι → Data} {x : ι → Positions} {n k j : ℕ}

lemma grow (h : Kept a x n) (b : Inputs a s) (w : ∀ z, Steps (s z) (x z))
    (t : 0 < n) (c i : Slot) :
    Grade a (n+1) (shiftCost c+cost i) (fun z=>x z c (n+1) i) := by
  have d:=((h.pull b c).apply (b.moment i))
  have r:=((b.rate.scale (LineJet.shift n)).mul (h c n le_rfl i)).move
    (m:=n+1) (j:=shiftCost c+cost i) (by omega)
  exact (((b.scale.scale ((n:ℝ)*((n:ℝ)+1))⁻¹).mul
    (d.add r)).move (by omega)).congr fun z=>(w z).step c i n t |>.symm

lemma keep (b : Inputs a s) (w : ∀ z, Steps (s z) (x z)) (n : ℕ) : Kept a x n := by
  induction n with
  | zero =>
    intro c k t i
    rw [Nat.eq_zero_of_le_zero t]
    simp only [fun z=>(w z).start]
    cases c <;> cases i <;> first | exact Grade.zero _ _ _ | exact Grade.const _ 1 (by decide)
  | succ n ih =>
    intro c k t i
    by_cases g : k≤n
    · exact ih c k g i
    rw [show k=n+1 by omega]
    by_cases u : 0<n
    · exact grow ih b w u c i
    rw [show n=0 by omega]
    simp only [fun z=>(w z).speed]
    cases c <;> cases i <;> first | exact Grade.zero _ _ _ | exact Grade.const _ 1 (by decide) | exact b.pitch | exact b.slope.move (by decide)

lemma Kept.triple (h : Kept a x n) (p : k≤n) (q : j≤n-k) :
    Grade a n 5 (fun z=>LineJet.volume (x z .first k) (x z .second j)
      (x z .third (n-k-j))) := by
  have r (b c d : Slot) (e : cost b+cost c+cost d=4) :=
    ((h .first k p b).mul (((h .second j (by omega) c).mul
      (h .third (n-k-j) (by omega) d)).sub
      (((h .second j (by omega) d).mul (h .third (n-k-j) (by omega) c)).move
        (by simp only [shiftCost];omega)))).move (m:=n) (j:=5) (by simp only [shiftCost]; omega)
  exact ((r .first .second .third rfl).add (r .second .third .first rfl)).add
    (r .third .first .second rfl)

theorem degree (b : Inputs a s) (n : ℕ) :
    Grade a n 5 (fun z=>LineJet.count (path (s z)) n) := by
  have h:=keep b (fun z=>steps (s z)) n
  unfold LineJet.count
  apply Grade.sum
  intro i hi
  apply Grade.sum
  intro k hk
  rw [mem_range] at hi hk
  exact h.triple (by omega) (by omega)

end

end LineArea
