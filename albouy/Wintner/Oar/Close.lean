module

public import Oar.Face
public import Oar.Vertical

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
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a a₁ b₁ c d : ℝ} {k : ℝ}

open Sail

open Ridge
variable {g : Profile} {l j' i' o : ι}

/-- Recover any component whose differences in one group are a
fixed multiple of differences in a known component. -/
lemma multiple (d : ∀ i j, tag m u i j=g → X j-X i=r*(Y j-Y i)) (i : ι) :
    rows m u g X i=r*rows m u g Y i := by
  simp only [rows,actOn,sliceSum,oneBin,interaction,mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases e : tag m u i j=g
  · simp only [e,ite_true,d i j e];ring
  simp only [e,ite_false,mul_zero]

omit [Fintype ι] in
lemma contracted (h : L.Holds Y) (d : ∀ i,X i=r*Y i) : L.Holds X :=
  h.both h (p:=r) (r:=0) (fun i j=>by rw [d,d];ring)

namespace Mode

variable (p : Mode m u b L x y z k a c)
include p

lemma horizontal (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) : resolves m u L x := by
  intro g h w
  obtain ⟨r,t,u₁,d⟩ := p.slopes h w
  apply contracted (p.vertical s l e g h w) (r:=r/t)
  apply multiple
  intro i j v
  rw [(d i j v).1,(d i j v).2,←mul_assoc,div_mul_cancel₀ _ u₁]

lemma closed (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) (f : L.res W=0) :
    L.res (force m W)=0 :=
  p.pitch.closed (p.vertical s l e) (p.horizontal s l e) f

end Mode

end Oar
