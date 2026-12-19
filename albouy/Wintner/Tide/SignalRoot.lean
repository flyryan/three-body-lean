module

public import Tide.ThroughRoot

@[expose] public section
noncomputable section
namespace Tide
open Set Filter Topology Polynomial
open Foam Horizon Reef
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
local notation "bk" => PowerSeries (PowerSeries ℝ)
local notation "bc" => (PowerSeries.C (R:=ps))
local notation "bx" => (PowerSeries.X (R:=ps))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
local notation "atₑ" => (PowerSeries.coeff (R:=ps))

local notation "cz" => PowerSeries ℂ
local notation "zc" => (PowerSeries.C (R:=ℂ))
local notation "zx" => (PowerSeries.X (R:=ℂ))
local notation "atₓ" => (PowerSeries.coeff (R:=ℂ))
variable {b A B : ℂ} {p q : ℤ} {c : ℝ} {z f g : ps} {R : Graph}
variable {F H U : bk} {F' H' : cz} {n : ℕ}
local notation "der" => (PowerSeries.derivative (R:=ps))
local notation "derZ" => (PowerSeries.derivative (R:=ℂ))
variable (d : Route b z R)
lemma Ready.collect (u : ∀ n, Through R c n p F) : ∃ F', Signal R c p F F' := by
  have e : ∀ n : ℕ, Ready R c (p+2*n) (atₑ n F) := fun n=>u n _ le_rfl
  choose a h using (show ∀ n : ℕ, ∃ t, Scaled R c (p+2*n) (atₑ n F) t from e)
  refine ⟨PowerSeries.mk a,?_⟩
  intro i
  rw [PowerSeries.coeff_mk]
  exact h i

include d
lemma Signal.root (u : Signal R c (-2*p) F F') (e : F*H^2=1)
    (k : Scaled R c p (atₑ 0 H) A) : ∃ H', Signal R c p H H' ∧ atₓ 0 H'=A ∧ F'*H'^2=1 := by
  obtain ⟨H',w⟩ := Ready.collect (R:=R) (c:=c) (p:=p) (F:=H)
    (fun _=>Through.root d u.through e k.ready)
  refine ⟨_,w,Scaled.unique d ?_ k,?_⟩
  · simpa using w 0
  have l := u.mul d (w.pow d 2)
  rw [e,show -2*p+(↑(2:ℕ):ℤ)*p=0 by omega] at l
  exact l.unique d (Signal.one d)

end Tide
