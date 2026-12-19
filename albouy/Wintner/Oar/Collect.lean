module

public import Oar.Pole

@[expose] public section
noncomputable section
namespace Oar
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a c : ℝ} {k : ℝ}

open Sail

open Ridge
variable {g : Profile} {o : ι}


def across (Y : ι→ℝ) : Face ι := fun i j=>Y i≠Y j

omit [Fintype ι] in
lemma across_sym (Y : ι→ℝ) : symmetric (across Y) := fun _ _=>ne_comm

namespace Mode
variable (p : Mode m u b L x y z k a c)
include p
local notation "Y₀" => angle u y
local notation "X₀" => angle u x

lemma across_iff (i j : ι) :
    across Y₀ i j ↔ mixed (tag m u i j) ∨ tag m u i j=rootTag k := by
  refine ⟨p.nonhorizontal,fun t w=>?_⟩
  have h := p.horizontal_edge t w
  have e : i=j := by by_contra g; exact p.pitch.disjoint i j g h
  subst j
  have a := p.level_rate.1.ne
  simp [tag,mixed,profile,rootTag,a] at t

lemma radial_y (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) :
    L.Holds (rows m u (rootTag k) Y₀) := by
  have h : rows m u (rootTag k) Y₀=actOn m u (straightBin m u) Y₀ := by
    funext i
    apply sum_congr rfl
    intro j _
    by_cases o : Y₀ i=Y₀ j
    · simp only [interaction,o,sub_self,mul_zero,ite_self]
    rcases p.nonhorizontal o with r|r
    · have n : tag m u i j≠rootTag k := by
        intro h
        rw [h,mixed,rootTag] at r
        nlinarith
      simp [oneBin,straightBin,n,r]
    simp [oneBin,straightBin,r,mixed,rootTag]
  rw [h]
  exact other (p.pitch.hY.both p.pitch.hX p.rate) (p.vertical s l e)

lemma collect {D : ι→ℝ}
    (f : ∀ g∈bins m u,mixed g → L.Holds (rows m u g D))
    (a : rootTag k∈bins m u → L.Holds (rows m u (rootTag k) D)) :
    L.Holds (actOn m u (across Y₀) D) := by
  let S := (bins m u).filter (fun g=>mixed g ∨ g=rootTag k)
  have h (g : Profile) (l : g∈S) : L.Holds (rows m u g D) := by
    obtain ⟨b,w|rfl⟩ := mem_filter.mp l
    · exact f g b w
    exact a b
  have y : actOn m u (across Y₀) D=(fun i=>∑ g∈S,rows m u g D i*1) := by
    funext i
    simp only [rows,actOn,sliceSum,mul_one]
    rw [sum_comm (s:=S)]
    apply sum_congr rfl
    intro j _
    by_cases r : across Y₀ i j
    · rw [sum_eq_single_of_mem _ (show tag m u i j∈S from
        mem_filter.mpr ⟨tagged m u i j,(p.across_iff _ _).mp r⟩)]
      · simp [r,oneBin]
      intro g _ t
      exact ite_eq_right (show ¬oneBin m u g i j from t.symm)
    rw [ite_eq_right r]
    symm
    apply sum_eq_zero
    intro g t
    apply ite_eq_right
    intro n
    change tag m u i j=g at n
    subst g
    exact r ((p.across_iff i j).mpr (mem_filter.mp t).2)
  rw [y]
  exact Grid.collection (f:=fun g=>rows m u g D) h (fun _=>1)

end Mode

end Oar
