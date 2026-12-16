module

public import ThreeBody.SpatialSideDecision

/-! # A mass-independent test using only the starting positions and velocities -/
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

def snapshot (x : Row) := (x.s 0,x.h 0,x.v 0)

def data (u v : E) := (⟪u,u⟫,⟪u,v⟫,⟪v,v⟫)

def rows (P V : Triple3) :=
  (data (a P) (a V),data (b P) (b V),data (c P) (c V))

def skew (P V : Triple3) : ℝ := ⟪a P,b V⟫ - ⟪a V,b P⟫

def Uniform (P V : Triple3) :=
  (rows P V).1 = (rows P V).2.1 ∧ (rows P V).2.1 = (rows P V).2.2

/-- Nine quadratic comparisons and, unless all three rows coincide, one more.
The test does not use the masses, gravity or any evaluation of a solution. -/
def Match (P V Q W : Triple3) :=
  rows P V = rows Q W ∧ (skew P V = skew Q W ∨ Uniform P V)

lemma close_iff : Close 0 x y ↔ snapshot x = snapshot y := by
  simp only [snapshot,Prod.mk.injEq]
  exact ⟨fun h => ⟨h.s.value,h.h.value,h.v.value⟩,
    fun h => ⟨.zero h.1,.zero h.2.1,.zero h.2.2⟩⟩

def triple (p : Shape) := (snapshot p.a,snapshot p.b,snapshot p.c)

lemma rows_iff : Rows 0 p q ↔ triple p = triple q := by
  simp only [triple,Prod.mk.injEq,←close_iff]
  exact ⟨fun h => ⟨h.a,h.b,h.c⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

lemma triple_inputs (H : MaximalFlight M P V D f) : triple (observed f) = rows P V := by
  simp only [triple,observed,snapshot,record,Edge.row,edge,H.position,H.velocity.deriv,
    rows,data,real_inner_self_eq_norm_sq]

lemma skew_inputs (H : MaximalFlight M P V D f) : (observed f).d 0 = skew P V := by
  simp only [observed,record,Edge.skew,edge,H.position,H.velocity.deriv,skew]

lemma uniform_inputs (H : MaximalFlight M P V D f) : EqualRows (observed f) ↔ Uniform P V := by
  rw [Uniform,←triple_inputs H,EqualRows,close_iff,close_iff]
  rfl

theorem inputs (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q) :
    Match P V Q W ↔ History D F f g := by
  have hf := dynamics H ho
  have hg := dynamics K hp
  rw [←five H K ho hp,←show Three 5 (observed f) (observed g) ↔ Observations 5 f g from
    ⟨observe hf,convert_obs hf hg⟩,compare_all hf hg,rows_iff,triple_inputs H,triple_inputs K,
    skew_inputs H,skew_inputs K,uniform_inputs H,Match]

end ThreeBody.Space.Sides
