module

public import ThreeBody.SevenDigits

/-! # Time ordering, closest pair and nominal rounding for all allowed table values -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Seven
/-- These are inequalities about data, with no claim that an ODE has
been integrated correctly. The input multiplier for velocities is 2*x. -/
def Within (x : ℝ) (t d : Fin 7 → ℝ) :=
  ∀ i, (data i).time.encloses x (t i) ∧ (data i).distance.encloses x (d i)

theorem centers (x : ℝ) :
    Within x (fun i => (data i).time.center x) (fun i => (data i).distance.center x) :=
  fun _ => ⟨Output.nonempty _ _,Output.nonempty _ _⟩

theorem widths (i : Fin 7) :
    (data i).time.width < 22/10^26 ∧ (data i).distance.width < 22/10^26 :=
  ⟨Output.width_lt (digits i).1,Output.width_lt (digits i).2.1⟩

variable {x : ℝ} {t d : Fin 7 → ℝ}

theorem windows (hx : |x| ≤ 1) (H : Within x t d) (i : Fin 7) :
    ((timeBin i:ℝ)/1000 < t i ∧ t i < ((timeBin i:ℝ)+1)/1000) ∧
    ((gapBin i:ℝ)/1000 < d i ∧ d i < ((gapBin i:ℝ)+1)/1000) := by
  have ht := Output.bound (digits i).2.2.1 hx (H i).1
  have hd := Output.bound (digits i).2.2.2.1 hx (H i).2
  push_cast at ht hd
  exact ⟨ht,hd⟩

/-- The seven time boxes are disjoint throughout the parameter interval.
The fifth entry is the only closest one even if each quantity moves
independently by its full recorded radius. -/
theorem table (hx : |x| ≤ 1) (H : Within x t d) :
    (∀ i, t i ∈ Ioo 0 12 ∧ d i ∈ Ioo 0 (3/5) ∧ (data i).pair = (1-i.val%2,2)) ∧
    StrictMono t ∧ (∀ i, i ≠ 4 → d 4 < d i) := by
  refine ⟨fun i => ?_,?_,fun i hi => ?_⟩
  · obtain ⟨⟨a,b⟩,⟨c,e⟩⟩ := windows hx H i
    have ha : (0:ℝ) ≤ timeBin i ∧ (timeBin i:ℝ)+1 ≤ 12000 ∧
        0 ≤ (gapBin i:ℝ) ∧ (gapBin i:ℝ)+1 ≤ 600 := by exact_mod_cast bin_ranges i
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,(digits i).2.2.2.2⟩ <;> linarith only [ha,a,b,c,e]
  · intro i j hij
    have ha : (timeBin i:ℝ)+1 ≤ timeBin j := by exact_mod_cast bin_order i j hij
    linarith only [ha,(windows hx H i).1.2,(windows hx H j).1.1]
  have ha : (gapBin 4:ℝ)+1 ≤ gapBin i := by exact_mod_cast closest_bin i hi
  linarith only [ha,(windows hx H 4).2.2,(windows hx H i).2.1]

def Agrees (o : Output) (y : ℝ) :=
  o.run72.contains y ∧ o.run144.contains y ∧ |y-(o.micro:ℝ)/1000000| < 1/2000000

theorem nominal (H : Within (1/2) t d) (i : Fin 7) :
    Agrees (data i).time (t i) ∧ Agrees (data i).distance (d i) :=
  ⟨Output.nominal_agreement (digits i).1 (H i).1,
    Output.nominal_agreement (digits i).2.1 (H i).2⟩

/-- A nonempty common interval for both run boxes at each output.
This only checks consistency of the numbers supplied. -/
theorem compatible (i : Fin 7) :
    ∃ a b, Agrees (data i).time a ∧ Agrees (data i).distance b :=
  ⟨_,_,nominal (centers (1/2)) i⟩

end Seven

end ThreeBody
