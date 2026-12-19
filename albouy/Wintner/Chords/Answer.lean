module

public import Chords.Patterns
public import Chords.Realize
public import Chords.Barycenter

/-! Wintner’s question under a local affine hypothesis, in arbitrary finite cardinality. -/
@[expose] public section
noncomputable section
namespace Chords
open Tilt Four
open scoped Matrix
open Set Filter Topology
variable {ι : Type} {a b c d e f i j k l o : ι} {x y m : ι → ℝ}
  {q v : ℝ → Row ι ℝ} {I : Set ℝ} {s u : ℝ}


variable [Fintype ι] {G : ℝ}

/-- A pair of equally massive opposite pairs with at most one additional mass,
or six equal masses with one of weight seven quarters. -/
theorem mass_test (N : 3<Fintype.card ι) (g : 0<G) (h : ∀ i,0<m i) :
    (∃ I q v, Four.Physical (fun i => G*m i) I q v ∧ ¬Plane I q ∧ LocalAffine I q) ↔
      Pairs m ∨ Six m := by
  rw [←supports_iff]
  constructor
  · rintro ⟨I,q,v,s,np,l⟩
    obtain ⟨a,b,c,x,y,f,_⟩ := (local_iff s g N np).mp l
    exact ⟨a,b,c,x,y,f⟩
  rintro ⟨a,b,c,x,y,f⟩
  obtain ⟨I,q,v,t,s,_,_,np,w⟩ := f.realize g h
  exact ⟨I,q,v,s,np,⟨0,t,x,y,(s.open_time.eventually_mem t).mono
    fun u e => (w u e).2.1.placed⟩⟩

/-- A fixed nontrivial permutation realizes central symmetry in the center-of-mass
frame, even at instants of collinearity. -/
theorem symmetry [DecidableEq ι]
    (N : 3 < Fintype.card ι) (hG : 0<G) (hm : ∀ i, 0<m i)
    (op : IsOpen I) (conn : IsPreconnected I) (h : ∀ t ∈ I, Apart (q t))
    (dq : ∀ t ∈ I, HasDerivAt q (v t) t)
    (dv : ∀ t ∈ I, ∀ i, HasDerivAt (fun u => v u i)
      (∑ j ∈ Finset.univ.erase i, ((G*m j) / (√((q t j-q t i) ⬝ᵥ (q t j-q t i)))^3)
        • (q t j - q t i)) t)
    (np : ¬Plane I q) (aff : LocalAffine I q) :
    ((Fintype.card ι=4 ∨ Fintype.card ι=5) ∨ Fintype.card ι=7) ∧
      (Pairs m ∨ Six m) ∧
      ∃ σ : Equiv.Perm ι, σ ≠ 1 ∧ Function.Involutive σ ∧ (∀ i,m (σ i)=m i) ∧
        ∀ t∈I, Central σ m (q t) ∧ Central σ m (v t) ∧
          ∀ i j,len (q t (σ i)-q t (σ j))=len (q t i-q t j) := by
  have ans := (moving_plane N hG hm op conn h dq dv np).mp aff
  refine ⟨ans.count,?_,ans.symmetry hm⟩
  obtain ⟨_,_,_,_,_,p,_⟩ := ans
  exact p.allowed

end Chords
