module

public import ThreeBody.SpatialSideLate

/-! # The first differing derivative, or equality for the entire motion -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Sides

open scoped RealInnerProductSpace
open ThreeBody.Release
variable {M : Masses} {P V : Triple3} {D : Set ℝ} {f g : ℝ → Triple3}
  {T i j k t : ℝ} {X Y Z : Edge}
open Signal (Branched analytic_series translated)
variable {F : Set ℝ} {Q W : Triple3} {h : Triple3 → ℝ} {w : ℕ → Sphere}
variable {n : ℕ}

variable {p q : Shape} {x y : Row}

theorem correct_at (P : Dynamics T i j k p) (Q : Dynamics T i j k q) :
    CorrectAt p q (compareData (key p) (key q)) := by
  unfold compareData
  split
  · rename_i h
    exact ⟨by decide,fun u => h (at_zero.mp u),fun _ h => (Nat.not_lt_zero _ h).elim⟩
  rename_i h
  have hs := not_not.mp h
  split
  · rename_i h
    exact first_difference (n:=0) (by decide) (at_zero.mpr hs)
      (fun u => h ((at_one P Q).mp u).2)
  rename_i hz
  have hh := not_not.mp hz
  split
  · rename_i h
    exact first_difference (n:=1) (by decide) ((at_one P Q).mpr ⟨hs,hh⟩)
      (fun u => h (initial_rows.mp ((second P Q).mp u)).2.2)
  rename_i hw
  have hv := initial_rows.mpr ⟨hs,hh,not_not.mp hw⟩
  split
  · rename_i hd
    exact (aligned P Q hv hd 5).1.sizes
  rename_i hd
  exact later_difference P Q hv hd

def Verdict (D F : Set ℝ) (f g : ℝ → Triple3) : Option ℕ → Prop
  | none => History D F f g
  | some r => r ≤ 5 ∧ ¬ Observations r f g ∧ ∀ k < r, Observations k f g

theorem verdict (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q) :
    Verdict D F f g (compareData (key (observed f)) (key (observed g))) := by
  have hf := dynamics H ho
  have hg := dynamics K hp
  have hc := correct_at hf hg
  cases he : compareData (key (observed f)) (key (observed g)) with
  | none =>
    rw [he] at hc
    exact (five H K ho hp).mp (observe hf hc)
  | some r =>
    rw [he] at hc
    exact ⟨hc.1,fun h => hc.2.1 (convert_obs hf hg h),fun k hk => observe hf (hc.2.2 k hk)⟩

theorem Verdict.iff_history {out : Option ℕ} (v : Verdict D F f g out)
    (H : MaximalFlight M P V D f) : out = none ↔ History D F f g := by
  cases out with
  | none => exact ⟨fun _ => v,fun _ => rfl⟩
  | some n => exact ⟨fun h => (by cases h),fun h => (v.2.1 (h.tests H n)).elim⟩

end ThreeBody.Space.Sides
