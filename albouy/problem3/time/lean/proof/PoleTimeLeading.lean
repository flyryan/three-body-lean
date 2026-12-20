import PoleTimeDrop

/-! The leading coefficient of a genuine dependence would furnish a rational clock. -/
namespace Three.PoleTime
noncomputable section
open Filter Topology RealPhase
open Data
variable {m : Data} {S : Set Snapshot} {I : Set ℝ} {p v : ℝ → Triple}
variable {t s h : ℝ} {L : V ℝ}


theorem NoClock.top (u : NoClock m S) {a : ℕ → Phase} {n : ℕ}
    (b : lower m a n n ∈ equationsOf S) : a (n+1) ∈ equationsOf S := by
  let c := -((n:ℝ)+1)
  have cn : c ≠ 0 := neg_ne_zero.mpr (by positivity)
  have e : m.derivative (sc c) = 0 := m.Dconst c
  have g : sc c * a (n+1) ∈ equationsOf S := by
    apply u (a n)
    have h := Ideal.mul_mem_left (equationsOf S) (sc c) b
    rw [prodD m.law,e]
    convert h using 1
    simp only [lower,c,map_neg]
    ring
  simpa only [←mul_assoc,←map_mul,inv_mul_cancel₀ cn,map_one,one_mul] using
    Ideal.mul_mem_left (equationsOf S) (sc c⁻¹) g

theorem detect (u : m.CartesianMotion I p v)
    (full : equationsOf (Trace.arc I p v) = equationsOf S) (clock : NoClock m S)
    {a : ℕ → Phase} {n : ℕ} (s : Silent a n I p v) :
    ∀ j ≤ n, a j ∈ equationsOf S := by
  induction n generalizing a with
  | zero =>
    intro j k
    have h : j = 0 := by omega
    rw [h,←full, Trace.on_arc]
    intro t w
    simpa [value,read] using s t w
  | succ n ih =>
    have d := clock.top (a:=a) (n:=n) (ih (drop u s) n le_rfl)
    have v₀ : Silent a n I p v := by
      rw [←full,Trace.on_arc] at d
      intro t w
      have e : read (p t,v t) (a (n+1)) = 0 := d t w
      simpa only [value,Finset.sum_range_succ _ (n+1),e,zero_mul,add_zero] using s t w
    intro j k
    rcases k.eq_or_lt with rfl|l
    · exact d
    exact ih v₀ j (Nat.le_of_lt_succ l)

end
end Three.PoleTime
