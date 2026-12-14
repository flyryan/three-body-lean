module

public import ThreeBody.SpaceNewtonRibbonPole

/-! # Use the auxiliary distance tables to prove clearance and force accuracy -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon
open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U V : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}

def Lens.lower (R : ℕ) (f : Lens) : ℚ := (low f.distance:ℚ)/R
def Lens.guard (R : ℕ) (f : Lens) : ℚ := (9999/10000)*f.lower R

/-- Check the gap lower bound after a possible position error of ρ per body. -/
def Lens.Secure (R : ℕ) (d ρ ε : ℚ) (f : Lens) : Prop :=
  d ≤ f.guard R ∧ f.guard R + 2*ρ + ε/d ≤ f.lower R ∧
  mass f.ratio ≤ R ∧ mass f.factor ≤ R

instance (R : ℕ) (d ρ ε : ℚ) (f : Lens) : Decidable (f.Secure R d ρ ε) := by
  unfold Lens.Secure; infer_instance

lemma atScale_cost (f : Table) (hr : 0 < R) (hf : mass f ≤ R) (hx : |x| ≤ 1) (ht : |t| ≤ 1) :
    |atScale R f x t| ≤ 1 := by
  have hh : 0 < (R:ℝ) := by exact_mod_cast hr
  rw [atScale,abs_div,abs_of_pos hh,div_le_iff₀ hh,one_mul]
  exact (val_cost f hx ht).trans (by exact_mod_cast hf)

lemma atScale_low (f : Table) (R : ℕ) (hx : |x| ≤ 1) (ht : |t| ≤ 1) :
    (((low f:ℚ)/R:ℚ):ℝ) ≤ atScale R f x t := by
  simp only [atScale,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
  exact div_le_div_of_nonneg_right (low_le f hx ht) (by positivity)

lemma timeValue_cost (f : Coeff) (hr : 0 < R) (hf : cost f ≤ R) (hx : |x| ≤ 1) :
    |timeValue R f x| ≤ 1 := by
  have hh : 0 < (R:ℝ) := by exact_mod_cast hr
  rw [timeValue,abs_div,abs_of_pos hh,div_le_iff₀ hh,one_mul]
  exact (eval_cost f hx).trans (by exact_mod_cast hf)

def Sheet.squareCode (g : Sheet) (i : Pair) : Code :=
  (square (pick i g.edges)).minus (Code.rect g.layout.bits g.layout.stride
    (pick i g.optics).distance).sq

lemma Sheet.area_test (hg : g.test L₀ R = true) (i : Pair) :
    g.layout.accepts (g.squareCode i) = true := by
  have hh := Sheet.lens_test hg i
  simp only [Lens.test,Bool.and_eq_true] at hh
  exact hh.1.1

lemma Sheet.area_read (g : Sheet) (i : Pair) (x t : ℝ) :
    Code.Says g.layout.bits g.layout.stride x t (g.squareCode i)
      (‖edge i (net g.position x t)‖^2 - val (pick i g.optics).distance x t ^2) :=
  (g.edge_code i x t).square.minus (val_code _ _ _ _ _).sq

lemma Sheet.area_scale (hr : 0 < R) (g : Sheet) (i : Pair) (x t : ℝ) :
    ‖edge i (net g.position x t)‖^2 - val (pick i g.optics).distance x t ^2 =
    (R:ℝ)^2 * (‖edge i (g.run R x t)‖^2 - atScale R (pick i g.optics).distance x t ^2) := by
  have hs : 0 < (R:ℝ) := by exact_mod_cast hr
  rw [Sheet.run,atTime,atScale,edge_smul,norm_smul,Real.norm_of_nonneg (by positivity)]
  field_simp

lemma Sheet.optic_errors (hr : 0 < R) (hp : 0 < g.layout.bits) (hg : g.test L₀ R = true)
    (i : Pair) (hx : |x| ≤ 1) (ht : |t| ≤ 1) :
    let f := pick i g.optics
    let D₀ := atScale R f.distance x t
    let r := atScale R f.ratio x t
    let a := atScale R f.factor x t
    let e := (g.layout.error R:ℝ)
    |‖edge i (g.run R x t)‖^2-D₀^2| ≤ e ∧
    |D₀*r-timeValue R g.span x| ≤ e ∧ |D₀*a-r^2| ≤ e := by
  have hs : 0 < (R:ℝ) := by exact_mod_cast hr
  dsimp only
  have hh := Sheet.lens_test hg i
  simp only [Lens.test,Bool.and_eq_true,Lens.compile,Sheet.clockCode] at hh
  refine ⟨scaled_test hr hp hx ht (g.area_read i x t) (Sheet.area_test hg i)
    (g.area_scale hr i x t),?_,?_⟩
  · refine scaled_test hr hp hx ht (((val_code _ _ _ _ _).prod (val_code _ _ _ _ _)).minus
      ((Code.says_row _).times R)) hh.1.2 ?_
    rw [atScale,atScale,timeValue,Int.cast_natCast]; field_simp
  · refine scaled_test hr hp hx ht (((val_code _ _ _ _ _).prod (val_code _ _ _ _ _)).minus
      (val_code _ _ _ _ _).sq) hh.2 ?_
    rw [atScale,atScale,atScale]; field_simp

variable {gap err : ℚ}

theorem Sheet.one (hr : 0 < R) (hp : 0 < g.layout.bits) (hg : g.test L₀ R = true)
    (hd : 0 < gap) (he : 0 ≤ err) (hc : cost g.span ≤ R)
    (hi : (pick i₀ g.optics).Secure R gap err (g.layout.error R))
    (hx : |x| ≤ 1) (ht : |t| ≤ 1) :
    let f := pick i₀ g.optics
    let D₀ := atScale R f.distance x t
    let u := edge i₀ (g.run R x t)
    let h := timeValue R g.span x
    |‖u‖-D₀| ≤ (g.layout.error R:ℝ)/gap ∧
    (f.guard R:ℝ) + 2*err ≤ ‖u‖ ∧
    ‖h^2 • pull u - pick i₀ (g.drive R x t)‖ ≤ (charge (g.layout.error R) gap:ℝ) := by
  dsimp only
  have ⟨hs,hk,hv,hw⟩ := hi
  have hd' : 0 < (gap:ℝ) := by exact_mod_cast hd
  have he' : 0 ≤ (err:ℝ) := by exact_mod_cast he
  have hs' : (gap:ℝ) ≤ (pick i₀ g.optics).guard R := by exact_mod_cast hs
  obtain ⟨h₁,h₂,h₃⟩ := Sheet.optic_errors hr hp hg i₀ hx ht
  have hm := (Rat.cast_le.mpr hk : (_:ℝ) ≤ _).trans
    (atScale_low (pick i₀ g.optics).distance R hx ht)
  rw [Rat.cast_add,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_div] at hm
  have hε : 0 ≤ (g.layout.error R:ℝ) := (abs_nonneg _).trans h₁
  have hpos : 0 ≤ (g.layout.error R:ℝ)/gap := by positivity
  have hv' := distance_error hd' (by linarith only [hm,he',hs',hpos]) h₁
  have hu : ((pick i₀ g.optics).guard R:ℝ) + 2*err ≤ ‖edge i₀ (g.run R x t)‖ := by
    linarith only [hm,(abs_le.mp hv').1]
  refine ⟨hv',hu,?_⟩
  rw [Sheet.pick_drive,charge]
  push_cast
  exact pole_error hd' (by linarith only [hs',hu,he']) (timeValue_cost _ hr hc hx) hv'
    (atScale_cost _ hr hv hx ht) (atScale_cost _ hr hw hx ht) h₂ h₃

end Ribbon

end Newton

end ThreeBody.Space
