module

public import Wake.Yield

@[expose] public section
noncomputable section
namespace Wake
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


def Exceptional (m : ι → ℝ) (q : ℝ → Row ι ℝ) (u : Row ι ℝ) :=
  (Straight u ∧ ¬Independent m u) ∨ (¬Straight u ∧ Parallel m u q)

lemma restricted (s : Separate m I q v u) (e : ∀ᶠ t in atTop,leanOn (q t))
    (o : ι) (ne : ¬Exceptional m q u) (p : Oar.Exceptional m q u) : Chords.LocalAffine I q := by
  rcases p with t|⟨t,l⟩
  · exact (ne (.inl t)).elim
  exact (principal s e t o l).resolve_right (fun k=>ne (.inr ⟨t,k⟩))

theorem symmetry {G : ℝ} (N : 3 < Fintype.card ι) (hG : 0<G) (hm : ∀ i,0<m i)
    (s : Separate (fun i=>G*m i) I q v u) (e : ∀ᶠ t in atTop,leanOn (q t))
    (np : ¬Plane I q) (ne : ¬Exceptional (fun i=>G*m i) q u) :
    Oar.Symmetry m I q v := by
  by_cases d : Oar.Exceptional (fun i=>G*m i) q u
  · obtain ⟨o⟩ := Fintype.card_pos_iff.mp (by omega : 0<Fintype.card ι)
    have f := (Chords.local_iff s.run hG N np).mp (restricted s e o ne d)
    obtain ⟨τ,z,a,b,c⟩ := f.symmetry hm
    refine ⟨τ,?_,a,b,.inl (fun t h=>⟨(c t h).1,(c t h).2.1⟩),
      fun t h i j=>⟨(c t h).2.2 i j,(c t h).2.1.lengths i j⟩⟩
    by_contra! t
    exact z (Equiv.ext t)
  exact Oar.symmetry N hG hm s e np d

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
    (changing : ¬Plane I q) (off : ¬Exceptional (fun i=>G*m i) q u) :
    Oar.Symmetry m I q v :=
  symmetry N hG hm ⟨Four.newton hG hm op conn h dq dv,late,distinct,limit⟩
    flat changing off

end Wake
