module

public import Beam.CrossSection

@[expose] public section
noncomputable section
namespace Beam
open Set Filter Topology Polynomial

open Four Tilt Horizon
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
variable {L : Grid ι} {Y : ι → ℝ} {W : Row ι ℝ}

theorem affinity (o : ι) (s : Separate m I q v u) (h : ∀ᶠ t in atTop,leanOn (q t))
    (p : ¬Plane I q) (r : Straight u) (a : Independent m u) :
    Chords.LocalAffine I q := by
  obtain ⟨x,y,z,f,k⟩ := r.choose
  obtain ⟨b,l⟩ := s.constant
  obtain ⟨i,j,w⟩ := cross_section s l p f k o
  have d := f.project k.ef o
  have e := f.project k.ez o
  have n := capture s l h f k.en a d e w
  have g := vanishing n s l h d e (own w).1 (own w).2 w k
  exact confined s (lock s n.fixed (fun _ => n.invariant) g)

/-- For linear escape to distinct, collinear limiting velocities which are
not themselves a central configuration, coplanarity forces an affine motion. -/
theorem classification {G : ℝ} (N : 3 < Fintype.card ι) (hg : 0<G)
    (s : Separate (fun i=>G*m i) I q v u) (h : ∀ᶠ t in atTop,leanOn (q t))
    (p : ¬Plane I q) (r : Straight u) (a : Independent (fun i=>G*m i) u) :
    Chords.History m I q v := by
  obtain ⟨o⟩ := Fintype.card_pos_iff.mp ((by decide : 0<3).trans N)
  exact (Chords.local_iff s.run hg N p).mp (affinity o s h p r a)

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
    (np : ¬Plane I q) (line : Straight u) (noncentral : Independent (fun i=>G*m i) u) :
    ((Fintype.card ι=4 ∨ Fintype.card ι=5) ∨ Fintype.card ι=7) ∧
      (Chords.Pairs m ∨ Chords.Six m) ∧
      ∃ σ : Equiv.Perm ι, σ ≠ 1 ∧ Function.Involutive σ ∧ (∀ i,m (σ i)=m i) ∧
        ∀ t∈I, Chords.Central σ m (q t) ∧ Chords.Central σ m (v t) ∧
          ∀ i j,len (q t (σ i)-q t (σ j))=len (q t i-q t j) := by
  have ans := classification N hG
    ⟨Four.newton hG hm op conn h dq dv,late,distinct,limit⟩ flat np line noncentral
  refine ⟨ans.count,?_,ans.symmetry hm⟩
  obtain ⟨_,_,_,_,_,p,_⟩ := ans
  exact p.allowed

#print axioms classification
#print axioms moving_plane

end Beam
