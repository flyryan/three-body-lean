module

public import Chords.Coordinates
public import Chords.Stable
public import Chords.Weights
public import Four.Equations

/-! Physical classification. The same reference list describes positions and velocities at every ordinary time. -/
@[expose] public section
noncomputable section
namespace Chords
open Tilt Four
open scoped Matrix
open Set Filter Topology
variable {ι : Type} {a b c d e f i j k l o : ι} {x y m : ι → ℝ}
  {q v : ℝ → Row ι ℝ} {I : Set ℝ} {s u : ℝ}


def History (m : ι→ℝ) (I : Set ℝ) (q v : ℝ → Row ι ℝ) : Prop :=
  ∃ a b c x y, Design m x y a b c ∧
    ∀ t∈I,Model (q t) a b c x y ∧ Model (v t) a b c x y

variable [Fintype ι]

omit [Fintype ι] in
theorem History.local (r : History m I q v) (o : IsOpen I) (np : ¬Plane I q) :
    LocalAffine I q := by
  obtain ⟨a,b,c,x,y,_,h⟩ := r
  have ne : I.Nonempty := by
    by_contra e
    exact np ⟨![1,0,0],fun x => by simpa using congrFun x 0,
      fun t ht => (e ⟨t,ht⟩).elim⟩
  obtain ⟨u,hu⟩ := ne
  exact ⟨u,hu,x,y,(o.eventually_mem hu).mono fun t e => (h t e).1.placed⟩

theorem local_iff {G : ℝ} (s : Four.Physical (fun i => G*m i) I q v)
    (hG : 0<G) (N : 3<Fintype.card ι) (np : ¬Plane I q) :
    LocalAffine I q ↔ History m I q v := by
  refine ⟨fun h => ?_,fun r => r.local s.open_time np⟩
  obtain ⟨u,hu,a,b,c,x,y,p,hq,hv⟩ := h.reduce s N np
  exact ⟨a,b,c,x,y,(design_scale hG.ne').mp p,p.propagate s hu hq hv⟩

theorem moving_plane [DecidableEq ι] {G : ℝ}
    (N : 3 < Fintype.card ι) (hG : 0<G) (hm : ∀ i, 0<m i)
    (op : IsOpen I) (conn : IsPreconnected I) (h : ∀ t ∈ I, Apart (q t))
    (dq : ∀ t ∈ I, HasDerivAt q (v t) t)
    (dv : ∀ t ∈ I, ∀ i, HasDerivAt (fun u => v u i)
      (∑ j ∈ Finset.univ.erase i, ((G*m j) / (√((q t j-q t i) ⬝ᵥ (q t j-q t i)))^3)
        • (q t j - q t i)) t)
    (np : ¬Plane I q) : LocalAffine I q ↔ History m I q v :=
  local_iff (newton hG hm op conn h dq dv) hG N np

theorem History.count (r : History m I q v) :
    (Fintype.card ι=4 ∨ Fintype.card ι=5) ∨ Fintype.card ι=7 := by
  obtain ⟨_,_,_,_,_,p,_⟩ := r
  exact p.card

end Chords
