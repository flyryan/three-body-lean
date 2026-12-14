module

public import ThreeBody.SpaceNewtonRibbonLens

/-! # Convert the signed circuit into a uniform six-derivative comparison -/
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

/-- Positive global floor for the distance and a margin for changes in G mᵢ. -/
structure Setup where
  size : ℕ
  model : Law
  perturb : ℚ
  away : ℚ

def Sheet.short (R : ℕ) (g : Sheet) : ℚ := (lo g.span:ℚ)/R
def Sheet.long (R : ℕ) (g : Sheet) : ℚ := (cost g.span:ℚ)/R

def Sheet.growth (C : Setup) (g : Sheet) : ℚ :=
  let a := g.optics.1.guard C.size
  let b := g.optics.2.1.guard C.size
  let c := g.optics.2.2.guard C.size
  let L := C.model
  g.long C.size ^ 2 * max (4*(L.b/a^3+L.c/c^3))
    (max (4*(L.c/b^3+L.a/a^3)) (4*(L.a/c^3+L.b/b^3)))

def Sheet.noise (C : Setup) (g : Sheet) : ℚ :=
  let ε := g.layout.error C.size
  3*ε + C.model.total*charge ε C.away + 2*C.perturb/C.away^2

def Sheet.Fence (C : Setup) (r : ℚ) (g : Sheet) : Prop :=
  0 < C.size ∧ 0 < C.away ∧ 0 ≤ C.perturb ∧ 0 ≤ r ∧
  0 < g.layout.bits ∧ 0 < g.short C.size ∧ cost g.span ≤ C.size ∧
  g.optics.1.Secure C.size C.away r (g.layout.error C.size) ∧
  g.optics.2.1.Secure C.size C.away r (g.layout.error C.size) ∧
  g.optics.2.2.Secure C.size C.away r (g.layout.error C.size) ∧
  g.test C.model C.size = true

instance (C : Setup) (r : ℚ) (g : Sheet) : Decidable (g.Fence C r) := by
  unfold Sheet.Fence; infer_instance

variable {C : Setup} {r₀ : ℚ}
namespace Sheet.Fence
variable (hg : g.Fence C r₀)

include hg
lemma size : 0 < C.size := hg.1
lemma away : 0 < (C.away:ℝ) := by exact_mod_cast hg.2.1
lemma pert : 0 ≤ (C.perturb:ℝ) := by exact_mod_cast hg.2.2.1
lemma radius : 0 ≤ (r₀:ℝ) := by exact_mod_cast hg.2.2.2.1
lemma bits : 0 < g.layout.bits := hg.2.2.2.2.1
lemma positive : 0 < (g.short C.size:ℝ) := by exact_mod_cast hg.2.2.2.2.2.1
lemma small : cost g.span ≤ C.size := hg.2.2.2.2.2.2.1
lemma test : g.test C.model C.size = true := hg.2.2.2.2.2.2.2.2.2.2

lemma secure (i : Pair) : (pick i g.optics).Secure C.size C.away r₀ (g.layout.error C.size) := by
  have ⟨h₁,h₂,h₃,_⟩ := hg.2.2.2.2.2.2.2
  cases i
  · exact h₁
  · exact h₂
  exact h₃

lemma guard (i : Pair) : (C.away:ℝ) ≤ (pick i g.optics).guard C.size := by
  exact_mod_cast (hg.secure i).1

lemma clock (hx : |x| ≤ 1) :
    (g.short C.size:ℝ) ≤ timeValue C.size g.span x ∧
    timeValue C.size g.span x ≤ (g.long C.size:ℝ) := by
  have hp : 0 < (C.size:ℝ) := by exact_mod_cast hg.size
  simp only [short,long,timeValue,Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast]
  exact ⟨div_le_div_of_nonneg_right (lo_le _ hx) hp.le,
    div_le_div_of_nonneg_right ((le_abs_self _).trans (eval_cost _ hx)) (by positivity)⟩

lemma span_pos (hx : |x| ≤ 1) : 0 < timeValue C.size g.span x :=
  hg.positive.trans_le (hg.clock hx).1

lemma spec (i : Pair) (hx : |x| ≤ 1) (ht : |t| ≤ 1) :
    let f := pick i g.optics
    let D₀ := atScale C.size f.distance x t
    let u := edge i (g.run C.size x t)
    let h := timeValue C.size g.span x
    |‖u‖-D₀| ≤ (g.layout.error C.size:ℝ)/C.away ∧
    (f.guard C.size:ℝ) + 2*r₀ ≤ ‖u‖ ∧
    ‖h^2 • pull u - pick i (g.drive C.size x t)‖ ≤
      (charge (g.layout.error C.size) C.away:ℝ) :=
  Sheet.one hg.size hg.bits hg.test hg.2.1 hg.2.2.2.1 hg.small (hg.secure i) hx ht

lemma guards (hx : |x| ≤ 1) (ht : |t| ≤ 1) :
    Tight.Separated (g.run C.size x t)
      ((g.optics.1.guard C.size:ℝ)+2*r₀)
      ((g.optics.2.1.guard C.size:ℝ)+2*r₀)
      ((g.optics.2.2.guard C.size:ℝ)+2*r₀) :=
  ⟨(hg.spec .ab hx ht).2.1,(hg.spec .bc hx ht).2.1,(hg.spec .ac hx ht).2.1⟩

lemma apart (hx : |x| ≤ 1) (ht : |t| ≤ 1) (hp : ‖P - g.run C.size x t‖ ≤ (r₀:ℝ)) :
    Apart P C.away := by
  have hs := (hg.guards hx ht).transfer hp
  exact ⟨(hg.guard .ab).trans hs.ab,(hg.guard .bc).trans hs.bc,(hg.guard .ac).trans hs.ac⟩

lemma force (hx : |x| ≤ 1) (ht : |t| ≤ 1) :
    ‖(timeValue C.size g.span x)^2 • pulls (g.run C.size x t) - g.drive C.size x t‖ ≤
      (charge (g.layout.error C.size) C.away:ℝ) :=
  join_bound (hg.spec .ab hx ht).2.2 (hg.spec .bc hx ht).2.2 (hg.spec .ac hx ht).2.2

end Sheet.Fence

end Ribbon

end Newton

end ThreeBody.Space
