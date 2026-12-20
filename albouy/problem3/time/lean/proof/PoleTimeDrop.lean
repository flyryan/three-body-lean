import PoleTimeSum

/-! Eliminating the leading power of time by a differentiated identity. -/
namespace Three.PoleTime
noncomputable section
open Filter Topology RealPhase
open Data
variable {m : Data} {S : Set Snapshot} {I : Set ℝ} {p v : ℝ → Triple}
variable {t s h : ℝ} {L : V ℝ}


/-- Combine a relation with its time derivative so the top power cancels. -/
def lower (m : Data) (a : ℕ → Phase) (n i : ℕ) :=
  a (n+1) * (m.derivative (a i) + sc ((i:ℝ)+1) * a (i+1)) -
    m.derivative (a (n+1)) * a i

lemma as_scalar {r : Snapshot} (u : m.Valid r) (c : ℝ) : read r (sc c) = c :=
  read_scalar u c

lemma cancel {r : Snapshot} (u : m.Valid r) (a : ℕ → Phase) (n : ℕ) (t : ℝ) :
    value (lower m a n) n t r =
      read r (a (n+1))*slope m a (n+1) t r -
        read r (m.derivative (a (n+1)))*value a (n+1) t r := by
  have b (j : ℕ) :
      read r (lower m a n j)*t^j =
        read r (a (n+1))*(read r (m.derivative (a j))*t^j) +
        read r (a (n+1))*(read r (a (j+1))*((j:ℝ)+1)*t^j) -
        read r (m.derivative (a (n+1)))*(read r (a j)*t^j) := by
    simp only [lower,map_sub,map_mul,map_add,as_scalar u]
    ring
  simp only [value,slope, Finset.sum_range_succ _ (n+1),b,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  ring

theorem drop (u : m.CartesianMotion I p v) {a : ℕ → Phase} {n : ℕ}
    (s : Silent a (n+1) I p v) : Silent (lower m a n) n I p v := by
  intro t w
  rw [cancel (Trace.valid u _ (Trace.holds w)), zero_slope u s w, s t w]
  ring

end
end Three.PoleTime
