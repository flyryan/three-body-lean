module

public import Loom.Expose
public import Loom.Clue

@[expose] public section
noncomputable section
namespace Loom
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding grav pivot_dot lever_dot angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
open Sail
local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {g : Profile} {n : V ℝ}
open Shadow
open Ridge
variable {L : Grid ι} {k a : ℝ} {h : Profile} {W : Row ι ℝ} {Z : ι→ℝ}

open Wake
variable {P : ι→ι→ℝ} {T : ι→ℝ}

variable (p : Wake.Deck m u b L x y z k a)
include p

lemma erase (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t))
    (r : resolves m u L x) (H : L.Holds (angle (L.res b) x)) :
    Chords.LocalAffine I q := by
  have h : L.res b=0 := by
    have j : L.res (L.res b)=L.res b := by
      change L.res (b-L.project b)=_
      rw [map_sub,L.closed,sub_zero]
    funext i
    have h₁ : angle (L.res b) x i=0 := by
      change L.res b i ⬝ᵥ x=0
      simpa only [←L.drop,j] using H i
    rw [p.resolved s l e r i,h₁,zero_smul]
    rfl
  exact confined s (Oar.cell s l p.fit (fun _=>p.closed r (p.vertical s l e)) h)

lemma gapped (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) (q₀ : Quiet m u y) (d : ¬Chords.LocalAffine I q) :
    ∃ Z, ¬L.Holds Z ∧ link m (site m u y) Z=0 ∧
      ∀ h∈bins m u,mixed h → L.Holds (flow m (N m u x y h) Z) := by
  by_cases r : resolves m u L x
  · let T := angle (L.res b) x
    let Y := site m u y
    let c := link m Y T / link m Y Y
    obtain ⟨_,_,_,H⟩ := p.companion s l e r
    refine ⟨T-c • Y,?_,?_,?_⟩
    · intro j
      apply d
      apply erase p s l e r
      apply j.both (around p).hY (p:=1) (r:=c)
      intro i k
      change T i-T k=1*((T-c • Y) i-(T-c • Y) k)+c*(Y i-Y k)
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    · rw [link_sub,sub_eq_zero]
      exact (div_mul_cancel₀ (link m Y T) (around p).positiveY.ne').symm
    intro h j w
    apply (clue p H r j w).both (r h j w) (p:=1) (r:=-c*portionY a k h)
    intro i o
    dsimp only [T,Y,site]
    rw [flow_sub,flow_sub,flow_level,N_y p,N_y p]
    ring
  unfold resolves at r
  push Not at r
  obtain ⟨g,h,w,n⟩ := r
  have t : Foam.Visit m I q v u b g := ⟨s,l,e,w,branches s g h⟩
  exact ⟨_,n,dot_free p q₀ h w,fun _=>projected p q₀ t h⟩

end Loom
