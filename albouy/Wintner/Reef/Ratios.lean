module

public import Reef.Tape
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section
noncomputable section
namespace Reef
open Set Filter Topology Polynomial
open Foam
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))

def Nonzero (a : TT) := ∀ c, ∀ᶠ u in 𝓝[>] (0:ℝ), a c u≠0

variable {a y f g h k : TT}

lemma Nonzero.one : Nonzero 1 := fun _ => Eventually.of_forall fun _ => one_ne_zero

lemma Nonzero.mul (p : Nonzero a) (q : Nonzero y) : Nonzero (a*y) := by
  intro c
  filter_upwards [p c,q c] with u i j
  exact mul_ne_zero i j

lemma point_nonzero (b : ℂ) : Nonzero (point b) := by
  intro c
  by_cases i : b=0
  · filter_upwards [self_mem_nhdsWithin] with u (e : 0<u)
    simp only [point,i,zero_add]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr e.ne')
  have w : Continuous fun u : ℝ => point b c u := by unfold point; fun_prop
  exact ((w.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds).eventually
    (eventually_ne_nhds (by simpa [point] using i))

lemma Same.local_eq (e : Same f g) (c : ℝ) :
    ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ), f c =ᶠ[𝓝 u] g c := by
  filter_upwards [eventually_eventually_nhdsWithin.mpr (e c),self_mem_nhdsWithin] with u i h
  rw [isOpen_Ioi.nhdsWithin_eq h] at i
  exact i

lemma Same.sub (e : Same f g) (p : Same h k) : Same (f-h) (g-k) :=
  fun c => (e c).sub (p c)

lemma Same.neg (e : Same f g) : Same (-f) (-g) := fun c => (e c).neg

lemma Same.cancel (n : Nonzero a) (e : Same (a*f) (a*g)) : Same f g := by
  intro c
  filter_upwards [n c,e c] with u p q
  exact mul_left_cancel₀ p q

lemma Along.div (e : Along f g) (d : Along h k) (n : Nonzero h) :
    Along (f/h) ((g*h-f*k)/(h*h)) := by
  intro c
  filter_upwards [e c,d c,n c] with u i j l
  simp only [Pi.div_apply,Pi.mul_apply,Pi.sub_apply]
  convert i.div j l using 1
  ring

lemma Along.change (e : Along f g) (w : Same a f) : Along a g := by
  intro c
  filter_upwards [w.local_eq c,e c] with u j d
  exact d.congr_of_eventuallyEq j

lemma Same.div (n : Nonzero h) (p : Same (h*a) f) : Same a (f/h) := by
  intro c
  filter_upwards [n c,p c] with u i j
  exact (eq_div_iff i).mpr ((mul_comm _ _).trans j)

end Reef
