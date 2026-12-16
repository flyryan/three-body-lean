module

public import ThreeBody.SpatialTripleLimitWindow

/-! # All three gaps simultaneously small, with an explicit bound on inertia -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
namespace TripleLimit
variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {f : ℝ → Triple3}
  {T s t u v G a b x y : ℝ} {n : ℕ}
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Enclosures (gap gap_pos)
variable {c : Code}

variable {d p : ℝ}

def diameter (Q : Triple3) :=
  max ‖Q.2.1-Q.1‖ (max ‖Q.2.2-Q.2.1‖ ‖Q.2.2-Q.1‖)

lemma diameter_cont : Continuous diameter := by unfold diameter; fun_prop

lemma Edges.size (h : Edges Q p) (hp : 0<p) (hg : 0<G) :
    diameter Q∈Icc (4*p) (5*p) ∧
    (masses G hg).spread Q∈Icc (16*p^2) (25*p^2) := by
  refine ⟨⟨h.1.1.trans (le_max_left _ _),max_le h.1.2 (max_le h.2.1.2 h.2.2.2)⟩,?_⟩
  have hx (v : ℝ) (hv : v∈Icc (4*p) (5*p)) : v^2∈Icc (16*p^2) (25*p^2) := by
    obtain ⟨ha,hb⟩ := hv
    constructor
    · nlinarith only [pow_le_pow_left₀ (by positivity) ha 2]
    nlinarith only [pow_le_pow_left₀ ((show 0<4*p by positivity).le.trans ha) hb 2]
  obtain ⟨a,b⟩ := hx _ h.1
  obtain ⟨c,d⟩ := hx _ h.2.1
  obtain ⟨e,f⟩ := hx _ h.2.2
  simp only [Masses.spread,Masses.relative,real_inner_self_eq_norm_sq,
    Masses.total,masses,mem_Icc]
  constructor <;> linarith only [a,b,c,d,e,f]

lemma shot_nearby (h : Range G) (hp : 0<p) (hl : p<1) (hx : |x|≤p^2/32)
    (H : MaximalFlight (masses G h.pos) here (shot x) D f) :
    Nearby G (p^2/10) here (shot x) D f := by
  have hm : |x|≤1/2 := hx.trans (by nlinarith only [hl,hp])
  refine ⟨h,H,by rw [sub_self,norm_zero]; positivity,?_,by positivity⟩
  rw [←radial]
  exact (distance hm).trans (hx.trans (by nlinarith only [sq_nonneg p]))

theorem close (h : Range G) (hp : 0<p) (hl : p<1) (hx : |x|≤p^2/32)
    (H : MaximalFlight (masses G h.pos) here (shot x) D f) :
    ∃ t∈Ioo (0:ℝ) 1, Icc 0 t ⊆ D ∧ (∀ u∈Icc 0 t, Sundman.ordinary (f u)) ∧
      Edges (f t) p ∧ diameter (f t)∈Icc (4*p) (5*p) ∧
        (masses G h.pos).spread (f t)∈Icc (16*p^2) (25*p^2) := by
  obtain ⟨t,ht,_,hi,ha,hb⟩ := (shot_nearby h hp hl hx H).approach hp hl le_rfl
  exact ⟨t,⟨ht.1,ht.2.trans (bounds h.pos h.high).2⟩,hi,ha,hb,hb.size hp h.pos⟩

end TripleLimit
end ThreeBody.Space
