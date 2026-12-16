module

public import ThreeBody.SpatialSideInputs

/-! # Six possible orders at which distances can first disagree -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Sides

open scoped RealInnerProductSpace
open ThreeBody.Release
variable {M : Masses} {P V : Triple3} {D : Set ℝ} {f g : ℝ → Triple3}
  {T i j k t : ℝ} {X Y Z : Edge}
open Signal (Branched analytic_series translated)
variable {F : Set ℝ} {Q W : Triple3} {h : Triple3 → ℝ} {w : ℕ → Sphere}
variable {n : ℕ}

variable {p q : Shape} {x y : Row}

abbrev ThreeValues (R : Type) := R × R × R

structure Readout (R : Type) where
  length : ThreeValues R
  slope : ThreeValues R
  speed : ThreeValues R
  signed : R
  deriving DecidableEq

def equal {R : Type} (x : ThreeValues R) : Prop := x.1 = x.2.1 ∧ x.2.1 = x.2.2

instance equal_dec {R : Type} [DecidableEq R] (x : ThreeValues R) : Decidable (equal x) := by
  unfold equal
  infer_instance

/-- The first derivative order at which a pairwise distance differs.
Zero means a difference of values and none means agreement at all times. -/
def compareData {R : Type} [DecidableEq R] (p q : Readout R) : Option ℕ :=
  if p.length ≠ q.length then some 0
  else if p.slope ≠ q.slope then some 1
  else if p.speed ≠ q.speed then some 2
  else if p.signed = q.signed then none
  else if ¬equal p.length then some 3
  else if ¬equal p.slope then some 4
  else if ¬equal p.speed then some 5
  else none

def key (p : Shape) : Readout ℝ :=
  ⟨(p.a.s 0,p.b.s 0,p.c.s 0),(p.a.h 0,p.b.h 0,p.c.h 0),(p.a.v 0,p.b.v 0,p.c.v 0),
    p.d 0⟩

theorem first_pair {z u v w : Row} {d l : Trace} {r : ℝ}
    (H : Law T i d x y z) (K : Law T r l u v w) :
    Same 1 x.s u.s ↔ x.s 0 = u.s 0 ∧ x.h 0 = u.h 0 :=
  ⟨fun h => ⟨h.value,(recover_h H K h).value⟩,
    fun h => ((Same.zero h.2).scale 2).rise h.1 H.size K.size⟩

theorem at_zero :
    Three 0 p q ↔ (key p).length = (key q).length := by
  simp only [key,Prod.mk.injEq]
  exact ⟨fun h => ⟨h.a.value,h.b.value,h.c.value⟩,
    fun h => ⟨.zero h.1,.zero h.2.1,.zero h.2.2⟩⟩

theorem at_one (P : Dynamics T i j k p) (Q : Dynamics T i j k q) :
    Three 1 p q ↔ (key p).length = (key q).length ∧ (key p).slope = (key q).slope := by
  have ha := first_pair P.first Q.first
  have hb := first_pair P.second Q.second
  have hc := first_pair P.third Q.third
  simp only [key,Prod.mk.injEq]
  refine ⟨fun h => ?_,fun h => ?_⟩
  · obtain ⟨a,b⟩ := ha.mp h.a
    obtain ⟨c,d⟩ := hb.mp h.b
    obtain ⟨e,f⟩ := hc.mp h.c
    exact ⟨⟨a,c,e⟩,b,d,f⟩
  exact ⟨ha.mpr ⟨h.1.1,h.2.1⟩,hb.mpr ⟨h.1.2.1,h.2.2.1⟩,hc.mpr ⟨h.1.2.2,h.2.2.2⟩⟩

theorem initial_rows : Rows 0 p q ↔ (key p).length = (key q).length ∧
    (key p).slope = (key q).slope ∧ (key p).speed = (key q).speed := by
  rw [rows_iff]
  simp only [triple,snapshot,key,Prod.mk.injEq]
  tauto

end ThreeBody.Space.Sides
