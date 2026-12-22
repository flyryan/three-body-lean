module

public import SideLaw.Five

/-! # An actual ambiguity through order four for every mass list -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Space.Sides.Example

open ThreeBody.Release
variable {M : Masses} {P V : Triple3} {D : Set ℝ} {f g : ℝ → Triple3}
  {T i j k t : ℝ} {X Y Z : Edge}
variable {F : Set ℝ} {Q W : Triple3} {n : ℕ}
variable {p q : Shape} {d e : ℝ}

def points : Triple3 := (!₂[1,0,0],!₂[0,1,0],!₂[0,0,1])

def plus : Triple3 := (!₂[1,2,0],!₂[-1,0,1],!₂[1,-1,0])

def minus : Triple3 := (!₂[1,0,2],!₂[1,0,-1],!₂[-1,1,0])

lemma ordinary : Sundman.ordinary points := by
  apply (ordinary_edges _).mpr
  have aux {x : E} (h : ‖x‖^2 = 2) : x ≠ 0 := by
    intro e
    norm_num [e] at h
  refine ⟨aux ?_,aux ?_,aux ?_⟩ <;>
    norm_num [points,norm3]

structure Measured (p : Shape) (d : ℝ) : Prop where
  sa : p.a.s 0 = 2
  sb : p.b.s 0 = 2
  sc : p.c.s 0 = 2
  ha : p.a.h 0 = 0
  hb : p.b.h 0 = 0
  hc : p.c.h 0 = 0
  va : p.a.v 0 = 9
  vb : p.b.v 0 = 6
  vc : p.c.v 0 = 9
  skew : p.d 0 = d

lemma forward (H : MaximalFlight M points plus D f) : Measured (observed f) (-6) := by
  constructor <;>
    simp only [observed,record,Edge.row,Edge.skew,edge,H.position,H.velocity.deriv] <;>
    norm_num [points,plus,a,b,c,norm3,dot3]

lemma reverse (H : MaximalFlight M points minus D f) : Measured (observed f) 6 := by
  constructor <;>
    simp only [observed,record,Edge.row,Edge.skew,edge,H.position,H.velocity.deriv] <;>
    norm_num [points,minus,a,b,c,norm3,dot3]

lemma Measured.match_rows (h : Measured p d) (u : Measured q e) : Rows 0 p q :=
  ⟨⟨.zero (h.sa.trans u.sa.symm),.zero (h.ha.trans u.ha.symm),.zero (h.va.trans u.va.symm)⟩,
   ⟨.zero (h.sb.trans u.sb.symm),.zero (h.hb.trans u.hb.symm),.zero (h.vb.trans u.vb.symm)⟩,
   ⟨.zero (h.sc.trans u.sc.symm),.zero (h.hc.trans u.hc.symm),.zero (h.vc.trans u.vc.symm)⟩⟩

lemma Measured.level (h : Measured p d) (u : Dynamics T i j k p) : EqualLengths 1 p :=
  ⟨((Same.zero (h.ha.trans h.hb.symm)).scale 2).rise (h.sa.trans h.sb.symm)
      u.first.size u.second.size,
    ((Same.zero (h.hb.trans h.hc.symm)).scale 2).rise (h.sb.trans h.sc.symm)
      u.second.size u.third.size⟩

theorem separate (H : MaximalFlight M points plus D f) (K : MaximalFlight M points minus F g) :
    Observations 4 f g ∧ ¬Observations 5 f g ∧ ¬History D F f g := by
  have hf := dynamics H ordinary
  have hg := dynamics K ordinary
  have h := forward H
  have l := reverse K
  obtain ⟨hs,hu⟩ := sharp hf hg (h.match_rows l) (h.level hf)
    (by rw [h.va,h.vb]; norm_num) (by rw [h.skew,l.skew]; norm_num)
  have hn : ¬Observations 5 f g := fun he => hu (convert_obs hf hg he)
  exact ⟨observe hf hs,hn,fun ht => hn (ht.tests H 5)⟩

/-- The fifth derivative is necessary even with the same starting positions,
for every choice of positive masses and gravitational constant. -/
theorem necessary (M : Masses) :
    ∃ (D F : Set ℝ) (f g : ℝ → Triple3),
      MaximalFlight M points plus D f ∧ MaximalFlight M points minus F g ∧
      Observations 4 f g ∧ ¬Observations 5 f g ∧ ¬History D F f g := by
  obtain ⟨D,f,H⟩ := spatial M points plus ordinary
  obtain ⟨F,g,K⟩ := spatial M points minus ordinary
  exact ⟨D,F,f,g,H,K,separate H K⟩

end ThreeBody.Space.Sides.Example
