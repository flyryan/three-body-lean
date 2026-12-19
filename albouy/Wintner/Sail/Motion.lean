module

public import Sail.Oblique

@[expose] public section
noncomputable section
namespace Sail
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle interaction
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c d : ℝ}

theorem classification {G : ℝ} (N : 3 < Fintype.card ι) (hg : 0<G)
    (s : Separate (fun i=>G*m i) I q v u) (h : ∀ᶠ t in atTop,leanOn (q t))
    (p : ¬Plane I q) (r : ¬Straight u) (a : test (fun i=>G*m i) u q) :
    Chords.History m I q v := by
  exact (Chords.local_iff s.run hg N p).mp (affinity s h r a)

theorem moving_plane [DecidableEq ι] {G : ℝ}
    (N : 3 < Fintype.card ι) (hG : 0<G) (hm : ∀ i, 0<m i)
    (op : IsOpen I) (conn : IsPreconnected I) (h : ∀ t ∈ I,Apart (q t))
    (dq : ∀ t∈I,HasDerivAt q (v t) t)
    (dv : ∀ t∈I,∀ i,HasDerivAt (fun r=>v r i)
      (∑ j ∈ Finset.univ.erase i, ((G*m j) / (√((q t j-q t i) ⬝ᵥ (q t j-q t i)))^3)
        • (q t j-q t i)) t)
    (late : ∀ᶠ t in atTop,t∈I) (distinct : Apart u)
    (limit : Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 u))
    (flat : ∀ᶠ t in atTop,∃ n : V ℝ,n ≠ 0 ∧ ∀ i j,(q t i-q t j) ⬝ᵥ n=0)
    (np : ¬Plane I q) (rank : ¬Straight u)
    (normal : test (fun i=>G*m i) u q) :
    ((Fintype.card ι=4 ∨ Fintype.card ι=5) ∨ Fintype.card ι=7) ∧
      (Chords.Pairs m ∨ Chords.Six m) ∧
      ∃ σ : Equiv.Perm ι, σ ≠ 1 ∧ Function.Involutive σ ∧ (∀ i,m (σ i)=m i) ∧
        ∀ t∈I, Chords.Central σ m (q t) ∧ Chords.Central σ m (v t) ∧
          ∀ i j,len (q t (σ i)-q t (σ j))=len (q t i-q t j) := by
  have ans := classification N hG
    ⟨Four.newton hG hm op conn h dq dv,late,distinct,limit⟩ flat np rank normal
  refine ⟨ans.count,?_,ans.symmetry hm⟩
  obtain ⟨_,_,_,_,_,p,_⟩ := ans
  exact p.allowed

#print axioms classification
#print axioms moving_plane

end Sail
