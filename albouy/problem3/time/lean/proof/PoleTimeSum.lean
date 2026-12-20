import PoleTestFinal
import LevelCriterionFinal
import SampledRead

/-! A finite polynomial law with explicit physical time, differentiated along any ordinary arc. -/
namespace Three.PoleTime
noncomputable section
open Filter Topology RealPhase
open Data
variable {m : Data} {S : Set Snapshot} {I : Set ℝ} {p v : ℝ → Triple}
variable {t s h : ℝ} {L : V ℝ}


def read (r : Snapshot) : Phase →+* ℝ := observe (relative r)
def value (a : ℕ → Phase) (n : ℕ) (t : ℝ) (r : Snapshot) :=
  ∑ i ∈ Finset.range (n+1), (read r (a i))*t^i

def slope (m : Data) (a : ℕ → Phase) (n : ℕ) (t : ℝ) (r : Snapshot) :=
  (∑ i ∈ Finset.range (n+1), read r (m.derivative (a i))*t^i) +
  (∑ i ∈ Finset.range n, (read r (a (i+1))*((i:ℝ)+1))*t^i)

def Silent (a : ℕ → Phase) (n : ℕ) (I : Set ℝ) (p v : ℝ → Triple) :=
  ∀ t ∈ I, value a n t (p t,v t) = 0

def NoClock (m : Data) (S : Set Snapshot) :=
  ∀ f g : Phase, g*m.derivative f - f*m.derivative g - g^2 ∈ equationsOf S → g ∈ equationsOf S

theorem shell (m : Data) (h : ℝ) (L : V ℝ) : NoClock m (m.shell h L) :=
  fun _ _ e => Classical.byContradiction fun y => PoleChart.Site.no_clock m h L y e

theorem chain (u : m.CartesianMotion I p v) (w : t ∈ I) (a : ℕ → Phase) (n : ℕ) :
    HasDerivAt (fun s => value a n s (p s,v s)) (slope m a n t (p t,v t)) t := by
  induction n with
  | zero =>
    simp only [value,slope,zero_add,Finset.range_one,Finset.sum_singleton,pow_zero,
      mul_one,Finset.range_zero,Finset.sum_empty,add_zero]
    exact u.project.chain w _
  | succ n ih =>
    have r : HasDerivAt (fun s => read (p s,v s) (a (n+1)))
        (read (p t,v t) (m.derivative (a (n+1)))) t := u.project.chain w _
    simp only [value,Finset.sum_range_succ _ (n+1)]
    convert! ih.fun_add (r.fun_mul ((hasDerivAt_id' t).pow (n+1))) using 1
    simp only [slope,Finset.sum_range_succ _ (n+1),Finset.sum_range_succ _ n,
      Nat.cast_add,Nat.cast_one,Nat.succ_sub_one,Pi.pow_apply]
    ring

theorem zero_slope (u : m.CartesianMotion I p v) {a : ℕ → Phase} {n : ℕ}
    (b : Silent a n I p v) (w : t ∈ I) :
    slope m a n t (p t,v t) = 0 := by
  have e : (fun _ => (0:ℝ)) =ᶠ[𝓝 t] fun s => value a n s (p s,v s) := by
    filter_upwards [u.op.mem_nhds w] with s j using (b s j).symm
  exact ((chain u w a n).congr_of_eventuallyEq e).unique (hasDerivAt_const _ _)

end
end Three.PoleTime
