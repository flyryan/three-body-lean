module

public import ThreeBody.SpaceFlyoutTuneInput

/-! # A rational estimator for the limiting signed pair spin -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Arithmetic Burrau
open Tidal.Shooting
open Tidal.Shooting.Tilt (mass initial base normal)
namespace Enclosures
namespace Tune
open Detect (cut cut_in)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {z : ℝ → Phase}
  {p k l e t s r : ℝ} {a : Number} {i j m n b : ℕ} {u : ℚ}
def Far (b : ℕ) (P : Triple3) := 80 < (Search.noise b:ℝ) * ‖Tidal.Detection.observer mass P‖^2

def Ticket (b : ℕ) (P Z : Triple3) (u : ℚ) :=
  Far b P ∧ |Tidal.spin P Z 2 - (u:ℝ)| ≤ (Search.noise b:ℝ)

/-- The test uses a strict exterior range condition plus an enclosure
of the instantaneous spin. The bit budget is absolute. -/
def rangeScore (b : ℕ) (w : Trio) :=
  ((known (Search.noise b)).times (distance w)).minus (known 80)

def measure (b n : ℕ) (w v : Trio) : Option ℚ :=
  if Detect.positive (rangeScore b w) n then
    let h := (oriented w v).data n
    if fine n b h then some (fraction n h.mid) else none
  else none

lemma score_ok (b : ℕ) (w : Trio) :
    0 < (rangeScore b w).val ↔ Far b (points w) := by
  simp only [rangeScore,Number.val_minus,Number.val_times,Number.val_known,distance_eq,sub_pos,Far]
  norm_num

lemma measure_ok {w v : Trio} (h : measure b n w v = some u) :
    Ticket b (points w) (points v) u := by
  unfold measure at h
  split at h
  next ha =>
    refine ⟨(score_ok _ _).mp (Detect.positive_sound ha),?_⟩
    dsimp only at h
    split at h
    next hh =>
      rw [←Option.some.inj h,←oriented_eq]
      exact ((oriented w v).rep.holds _).accurate hh
    contradiction
  contradiction

lemma measure_complete {w v : Trio} (h : Far b (points w)) :
    ∀ᶠ n in atTop, (measure b n w v).isSome = true := by
  filter_upwards [Detect.positive_eventual ((score_ok _ _).mpr h),
    (oriented w v).rep.eventually_fine b] with n hp hn
  simp [measure,hp,hn]

lemma Ticket.correct (g : Slow.Trial p k D f) (ht : 0 ≤ t)
    (h : Ticket (b+1) (f t) (deriv f t) u) :
    |Slow.target p k - (u:ℝ)| ≤ (Search.noise b:ℝ) := by
  have hh : |signed f t - (u:ℝ)| ≤ (Search.noise (b+1):ℝ) := h.2
  apply (abs_sub_le _ (signed f t) _).trans
  apply (add_le_add (g.accurate ht (Search.noise_pos _) h.1).le hh).trans_eq
  simp only [Search.noise,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,pow_succ]
  ring

end Tune
end Enclosures

end ThreeBody.Space
