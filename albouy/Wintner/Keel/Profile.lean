module

public import Keel.Ray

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

variable (p : Wake.Deck m u b L x y z k a)
include p

lemma elements (_n : e.1≠e.2) :
    (group m u e).1= -(a*along u A₁ e^2+k*along u B₁ e^2) ∧
    (group m u e).2= a^2*along u A₁ e^2+k^2*along u B₁ e^2 := by
  obtain ⟨_,v,f⟩ := p.norms e.1 e.2
  simp only [group,tag,profile,along,site,Ridge.diff,base,div_pow,len_sq,v,f]
  constructor <;> simp only [div_eq_mul_inv] <;> ring

lemma baseline {d : Loft.Dot} {f : ps} (r : Loft.Ready d a k f)
    (n : e.1≠e.2) : Head (Loft.size d (along u A₁ e^2)) (poly (group m u e)) := by
  have t := ((r.u.mul (head_const (along u A₁ e^2))).add
    (r.v.mul (head_const (1-along u A₁ e^2))))
  have z : 1-along u A₁ e^2=along u B₁ e^2 := sub_eq_iff_eq_add'.mpr (unit p n).symm
  suffices poly (group m u e)=ray a^2 *pc (along u A₁ e^2) +
      ray k^2*pc (1-along u A₁ e^2) by rw [this];exact t
  rw [poly,(elements p n).1,(elements p n).2]
  have w : pc (along u A₁ e^2) + pc (along u B₁ e^2)=1 := by
    rw [←map_add,unit p n,map_one]
  rw [z]
  simp only [_root_.map_neg,_root_.map_add,_root_.map_mul,
    _root_.map_pow (PowerSeries.C (R:=ℝ)) a,_root_.map_pow (PowerSeries.C (R:=ℝ)) k,ray]
  linear_combination -w

lemma assigned {d : Loft.Dot} {f : ps} (r : Loft.Ready d a k f)
    (T : Label→ℝ) : Loft.Assign d (along u A₁) (bias m u T B₁)
      (bins m u) (share a k) (group m u) :=
  ⟨fun _=>tagged _ _ _ _,fun _ w=>(sizes p (vary w)).1,fun _ w=>baseline p r (vary w)⟩

end Keel
