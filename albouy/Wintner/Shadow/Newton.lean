module

public import Shadow.Law

@[expose] public section
noncomputable section
namespace Shadow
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
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c : ℝ} {k : ℝ}

open Sail

local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {q' v' : ℝ → Row ι ℝ} {b' : Row ι ℝ} {n : V ℝ}

open Ridge
variable {A B : ι→ι→ℝ} {g : Profile} {D E : ι→ι→ps} {l : Profile → ps}

/-- With at least five labels, the non-affine gravitational response of the
velocity diagram forces one half-turn realizing the complete symmetry. -/
theorem half_turn (N : 4 < Fintype.card ι) (s : Separate m I q v u)
    (h : ∀ᶠ t in atTop,leanOn (q t)) (np : ¬Plane I q) (w : breakUp m u) :
    ∃ (τ : Equiv.Perm ι) (x : V ℝ), (∀ i,τ (τ i)=i) ∧ (∀ i,m (τ i)=m i) ∧
      (∃ i,τ i≠i) ∧ (∃ i,τ i=i) ∧ x ⬝ᵥ x=1 ∧ Linked τ x false u ∧
      ∀ t∈I,Linked τ x false (q t) ∧ Linked τ x false (v t) := by
  obtain ⟨b,l⟩ := s.constant
  obtain ⟨x,y,z,k,p⟩ := Crown.start h s l np w
  obtain ⟨τ,a⟩ := p.matching N s h l
  refine ⟨τ,x,a.rev,a.mass,a.move,?_,p.norm,a.link p,Motion.symmetry p a s h l⟩
  obtain ⟨i,g⟩ := a.zero
  exact ⟨i,Crown.same (p.chart s l h) (a.twin i).toOpp
    (Crown.origin (m:=m) (X:=angle u x) (Z:=offset m u x k) g).toOpp⟩

theorem moving_plane [DecidableEq ι] {G : ℝ}
    (N : 4 < Fintype.card ι) (hG : 0<G) (hm : ∀ i, 0<m i)
    (op : IsOpen I) (conn : IsPreconnected I) (h : ∀ t ∈ I,Apart (q t))
    (dq : ∀ t∈I,HasDerivAt q (v t) t)
    (dv : ∀ t∈I,∀ i,HasDerivAt (fun r=>v r i)
      (∑ j ∈ Finset.univ.erase i, ((G*m j) / (√((q t j-q t i) ⬝ᵥ (q t j-q t i)))^3)
        • (q t j-q t i)) t)
    (late : ∀ᶠ t in atTop,t∈I) (distinct : Apart u)
    (limit : Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 u))
    (flat : ∀ᶠ t in atTop,∃ n : V ℝ,n ≠ 0 ∧ ∀ i j,(q t i-q t j) ⬝ᵥ n=0)
    (rank : breakUp (fun i=>G*m i) u) (changing : ¬Plane I q) :
    ∃ (τ : Equiv.Perm ι) (x : V ℝ), (∀ i,τ (τ i)=i) ∧ (∀ i,m (τ i)=m i) ∧
      (∃ i,τ i≠i) ∧ (∃ i,τ i=i) ∧ x ⬝ᵥ x=1 ∧ Linked τ x false u ∧
      ∀ t∈I,Linked τ x false (q t) ∧ Linked τ x false (v t) ∧
       ∀ i j,len (q t (τ i)-q t (τ j))=len (q t i-q t j) := by
  have s : Separate (fun i=>G*m i) I q v u :=
    ⟨Four.newton hG hm op conn h dq dv,late,distinct,limit⟩
  obtain ⟨τ,x,j,a,b,c,d,e,f⟩ := half_turn N s flat changing rank
  refine ⟨τ,x,j,fun i=>mul_left_cancel₀ hG.ne' (a i),b,c,d,e,?_⟩
  intro t ht
  obtain ⟨g,k⟩ := f t ht
  refine ⟨g,k,fun i l=>?_⟩
  rw [g i l,move_length]

#print axioms half_turn
#print axioms moving_plane

end Shadow
