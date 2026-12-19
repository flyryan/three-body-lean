module

public import Lath.Start

@[expose] public section
noncomputable section
namespace Keel
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle
open Beam Finset Ridge Wake Sail Loom Shadow
open scoped Matrix Classical
open Pier
variable {m X Y Z T W : Label→ℝ} {i j : Label} {P : Label→Label→ℝ}
  {L : Grid Label}
variable {u b : Row Label ℝ} {x y z : V ℝ} {k a : ℝ} {g : Profile}
variable {q v : ℝ → Row Label ℝ} {I : Set ℝ}
variable {τ : Equiv.Perm Label} {o : Bool} {r s : ℝ}
local notation "A₁" => (site m u x)
local notation "B₁" => (site m u y)
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))

open Lath
variable {e : Slot}

def group (m : Label→ℝ) (u : Row Label ℝ) (e : Slot) := tag m u e.1 e.2

def base (u : Row Label ℝ) (e : Slot) := len (u e.2-u e.1)

def along (u : Row Label ℝ) (W : Label→ℝ) (e : Slot) := (W e.2-W e.1)/base u e

def share (a k : ℝ) (g : Profile) := 1-portionY a k g

def bias (m : Label→ℝ) (u : Row Label ℝ) (T Y : Label→ℝ) (e : Slot) :=
  -tap m T Y e * (base u e)⁻¹^3 * 3 * along u Y e

def weight (m : Label→ℝ) (u : Row Label ℝ) (T Y : Label→ℝ) :=
  Loft.total (group m u) (bias m u T Y) (along u T)

variable (p : Wake.Deck m u b L x y z k a)
include p

lemma positive (n : e.1≠e.2) : 0<base u e :=
  len_pos (sub_ne_zero.mpr (p.disjoint _ _ n.symm))

omit p in
lemma vary {T W : Label→ℝ} (n : bias m u T W e≠0) : e.1≠e.2 := by
  intro v
  apply n
  simp [bias,tap,v]

lemma sizes (n : e.1≠e.2) :
    along u A₁ e ^ 2 = share a k (group m u e) ∧
    along u B₁ e ^ 2 = portionY a k (group m u e) := by
  have d := pow_ne_zero 2 (positive p n).ne'
  simp only [along,site,Ridge.diff,div_pow,group,share]
  exact ⟨(div_eq_iff d).mpr (sizeX p _ _),(div_eq_iff d).mpr (sizeY p _ _)⟩

lemma unit (n : e.1≠e.2) :
    along u A₁ e ^ 2 + along u B₁ e ^ 2 =1 := by
  rw [(sizes p n).1,(sizes p n).2,share,sub_add_cancel]

end Keel
