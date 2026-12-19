module

public import Lath.Basis

@[expose] public section
noncomputable section
namespace Lath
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

variable (p : Frame m (site m u x) (site m u y) Z L)
include p

variable (u₀ : Shuttle.Special m u b L x y z k a τ o)
include u₀

omit p in
lemma top (h : ∑ i,m i*T i=0) :
    proj m T z u=0 ∧ proj m T z (force m u)=0 ∧ proj m T z b=proj m T y u := by
  have j : Comb (angle u x) (angle u y) (angle u z) 0 0 := by
    intro i j
    rw [zero_mul,zero_mul,add_zero]
    exact (sub_dotProduct _ _ _).symm.trans (u₀.deck.flat i j)
  have v : Comb (angle u x) (angle u y) (angle b z) 0 1 := by
    intro i j
    rw [zero_mul,one_mul,zero_add]
    exact u₀.deck.tilt i j
  unfold proj
  rw [axis h j,axis h v]
  simp [proj,coeff,link,angle,u₀.deck.normal]

lemma normal_facts :
    proj m A₁ z b=0 ∧ proj m B₁ z b=1 ∧ proj m Z z b=0 := by
  obtain ⟨i,j,h⟩ := positionY p
  rw [(top u₀ p.zeroX).2.2,(top u₀ p.zeroY).2.2,(top u₀ p.zeroZ).2.2]
  exact ⟨i,j,h⟩

lemma zero_column (s : Separate m I q v u) (h : L.Holds T) :
    Head (entry m Z T q) 0 :=
  entry_zero s p (u₀.deck.entire u₀.fit (fit_y u₀.deck u₀.quiet) h)

lemma yx (s : Separate m I q v u) :
    Head (entry m B₁ A₁ q) 0 := by
  have h := entry_head s B₁ A₁
  have e (g : Profile) : coeff m B₁ (rows m u g A₁)=0 := by
    have q := xy u₀.deck u₀.warp g
    rw [coeff,div_eq_zero_iff] at q
    rw [coeff,←Loom.piece,Loom.symmetry (stripe_even _ _ _),Loom.piece,
      q.resolve_right p.positiveX.ne',zero_div]
  rwa [sum_eq_zero (fun g _=>by rw [e g,map_zero,mul_zero])] at h

end Lath
