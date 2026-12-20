module

public import Horizon.Step
public import Horizon.Implicit

@[expose] public section
noncomputable section
namespace EqualStep
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {f g h q v : ℝ → ℝ} {u w a c d b : ℝ} {n i k : ℕ} {s p r : ps}

/-- The expansions here contain no logarithms. -/
def coeffs (s : ps) : Deck := fun i => C (cf i s)
def Matches (n : ℕ) (f : ℝ → ℝ) (s : ps) : Prop := Fits f (coeffs s) n
def Regular (n : ℕ) (f : ℝ → ℝ) : Prop := ∃ s, Matches n f s
def Series (f : ℝ → ℝ) (s : ps) : Prop := ∀ n, Matches n f s

lemma Matches.down (h : Matches n f s) (e : k ≤ n) : Matches k f s :=
  Fits.down h e

lemma Matches.value (h : Matches n f s) : Tendsto f atTop (𝓝 (cf 0 s)) := by
  simpa [coeffs] using Fits.value h

lemma Matches.change (h : Matches n f s) (e : Tiny n (fun x => g x - f x)) : Matches n g s :=
  Fits.change h e

lemma Matches.congr (h : Matches n f s) (e : f =ᶠ[atTop] g) : Matches n g s := by
  apply h.change
  have t : Tiny n (fun _ => 0) := by simp [Tiny]
  exact t.congr (e.mono fun x he => by dsimp; rw [he,sub_self])

lemma Matches.unique (h : Matches n f s) (a : Matches n f p) (e : k≤n) :
    cf k s = cf k p := C_injective (Fits.unique h a k e)

lemma Matches.add (h : Matches n f s) (a : Matches n g p) :
    Matches n (fun t => f t + g t) (s+p) := by
  have e := Fits.plus h a
  unfold Matches
  convert e using 1
  funext j
  simp [coeffs]

lemma Matches.sub (h : Matches n f s) (a : Matches n g p) :
    Matches n (fun t => f t - g t) (s-p) := by
  have e := Fits.minus h a
  unfold Matches
  convert e using 1
  funext j
  simp [coeffs]

lemma Matches.mul (h : Matches n f s) (a : Matches n g p) :
    Matches n (fun t => f t * g t) (s*p) := by
  have e := Fits.mul h a
  unfold Matches
  convert e using 1
  funext j
  simp [coeffs,convolution,PowerSeries.coeff_mul]

lemma Matches.shift (h : Matches n f s) :
    Matches (n+1) (fun t => f t/t) (s*px) := by
  have e : coeffs (s*px)=shiftOp (coeffs s) := by
    funext k
    cases k <;> simp [coeffs,shiftOp,PowerSeries.coeff_succ_mul_X]
  rw [Matches,e]
  exact Fits.shift h

lemma const (a : ℝ) : Series (fun _ => a) (pc a) := by
  intro n
  refine ⟨fun i _ => by simp [coeffs],?_⟩
  have e (t : ℝ) : Horizon.cut (coeffs (pc a)) n t=a := by
    rw [Horizon.cut,Finset.sum_eq_single_of_mem 0 (by simp)]
    · simp [coeffs]
    intro i _ hi
    simp [coeffs,PowerSeries.coeff_C,hi]
  simp [Tiny,e]

lemma regular_zero (e : Tendsto f atTop (𝓝 a)) : Regular 0 f := by
  refine ⟨pc a,fun i _ => by simp [coeffs],?_⟩
  simpa [coeffs,Tiny,Horizon.cut] using e.sub_const a

lemma assemble (h : ∀ n, Regular n f) : ∃ s, Series f s := by
  choose v k using h
  let U := PowerSeries.mk fun i => cf i (v i)
  refine ⟨U,fun n => ⟨fun i _ => by simp [coeffs],?_⟩⟩
  refine (Fits.rem (k n)).congr (Eventually.of_forall fun t => ?_)
  dsimp only
  congr 1
  refine cut_congr ?_ _
  intro i hi
  simp only [U,coeffs,PowerSeries.coeff_mk]
  rw [((k n).down hi).unique (k i) le_rfl]

lemma Series.eq (h : Series f s) (a : Series f p) : s=p :=
  PowerSeries.ext fun n => (h n).unique (a n) le_rfl

lemma Series.congr (h : Series f s) (e : f =ᶠ[atTop] g) : Series g s :=
  fun k => (h k).congr e

end EqualStep
