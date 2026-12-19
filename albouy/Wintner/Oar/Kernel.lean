module

public import Oar.Collect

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

/-- If the quoted variation is constant on all vertices then the
underlying list is constant. The only edges used are those joining
different levels of Y. -/
lemma rigidity (p : ∀ i,0<m i) (w : Apart u) (z : ∃ i j,Y i≠Y j)
    (f : ∀ i j, actOn m u (across Y) Z i-actOn m u (across Y) Z j=0) :
    ∀ i j,Z i=Z j := by
  have goes (i j) (e : Y i≠Y j) : Z i=Z j := by
    by_contra t
    have l := Ridge.energy (across_sym Y) p w (i:=i) (j:=j) e t
    have b (r) : actOn m u (across Y) Z r=actOn m u (across Y) Z i := sub_eq_zero.mp (f r i)
    have d (r) : m r*actOn m u (across Y) Z r*level m Z r =
        m r*level m Z r*actOn m u (across Y) Z i := by rw [b r];ring
    simp only [d,←sum_mul,at_mean p Z i,zero_mul] at l
    exact lt_irrefl _ l
  obtain ⟨i,j,t⟩ := z
  have eq (r) : Z r=Z i := by
    by_cases a : Y r=Y i
    · exact (goes _ j (a.symm ▸ t)).trans (goes i j t).symm
    exact goes r i a
  exact fun r s=>(eq r).trans (eq s).symm

lemma pullback (p : ∀ i,0<m i) (w : Apart u) (z : ∃ i j,Y i≠Y j)
    (f : Comb (actOn m u (across Y) X) (actOn m u (across Y) Y)
      (actOn m u (across Y) Z) r s) : Comb X Y Z r s := by
  let F (i : ι) := r*X i+s*Y i
  have k : Comb X Y F r s := by intro i j; dsimp only [F];ring
  have b : Comb Z F (Z-F) 1 (-1) := by intro i j;simp;ring
  have h (i j) : actOn m u (across Y) (Z-F) i-actOn m u (across Y) (Z-F) j=0 := by
    rw [actOn_linear b,actOn_linear b,actOn_linear k,actOn_linear k]
    linear_combination f i j
  intro i j
  have a := rigidity p w z h i j
  simp only [Pi.sub_apply,F] at a
  linear_combination a

end Oar
