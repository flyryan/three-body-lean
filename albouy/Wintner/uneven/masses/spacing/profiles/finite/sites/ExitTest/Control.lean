module

public import ExitTest.Estimate

@[expose] public section
noncomputable section
namespace ExitTest

open Set Filter Topology

/-- A finite set of functions on a future ray, to be estimated together. -/
structure ListOfTests where
  member : ℕ → ℝ → ℝ
  last : ℕ

namespace ListOfTests
variable {L : ListOfTests} {b t C : ℝ} {i k : ℕ} {f g : ℝ → ℝ}

/-- The same upper bound applies to the whole list on the entire tail. -/
def Bound (L : ListOfTests) (t C : ℝ) : Prop :=
  ∀ i ≤ L.last, ∀ x ≥ t, |L.member i x| ≤ C

def Small (L : ListOfTests) (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ t in atTop, ∀ C ≥ 0, L.Bound t C → |f t| ≤ ε*C / √t

lemma Bound.later (a : L.Bound b C) (h : b ≤ t) : L.Bound t C :=
  fun i k x u => a i k x (h.trans u)

lemma add (a : L.Small f) (b : L.Small g) : L.Small (fun t => f t + g t) := by
  intro ε p
  filter_upwards [a _ (half_pos p),b _ (half_pos p)] with t u v C n h
  refine (abs_add_le _ _).trans ((add_le_add (u C n h) (v C n h)).trans ?_)
  exact le_of_eq (by ring)

lemma nil (L : ListOfTests) : L.Small (fun _ => 0) := by
  intro ε p
  exact Eventually.of_forall fun t C n _ => by rw [abs_zero]; positivity

lemma multiple (b : i ≤ L.last) (h : Tendsto (fun t => f t / √t) atTop (𝓝 0)) :
    L.Small (fun t => f t * L.member i t / t) := by
  intro ε p
  filter_upwards [eventually_gt_atTop 0,h.eventually (Metric.ball_mem_nhds 0 p)]
    with t u a C n m
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (Real.sqrt_pos.2 u)] at a
  rw [abs_div,abs_mul,abs_of_pos u]
  calc
    _ = |f t| / √t * |L.member i t| / √t := by
      rw [div_mul_eq_mul_div,←div_mul_eq_div_div,Real.mul_self_sqrt u.le]
    _ ≤ ε*C / √t := by
      gcongr
      exact m i b t le_rfl

lemma backward (h : L.Small g) (d : Shift k f g) (l : Tendsto f atTop (𝓝 0)) :
    L.Small f := by
  intro ε p
  obtain ⟨x,v⟩:=eventually_atTop.mp (d.and (h _ (half_pos p)))
  filter_upwards [eventually_ge_atTop x,eventually_ge_atTop 1] with t a w C n m
  have z := back (k:=k) (g:=g) w (show 0≤ε/2*C by positivity) l
    (fun y u => (v y (a.trans u)).1)
    (fun y u => (v y (a.trans u)).2 C n (m.later u))
  rwa [show 2*(ε/2*C)=ε*C by ring] at z

end ListOfTests

end ExitTest
