module

public import SideLaw.Physical

/-! # The nine scalar data and the one remaining sign -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Space.Sides

open ThreeBody.Release
variable {M : Masses} {P V : Triple3} {D : Set ℝ} {f g : ℝ → Triple3}
  {T i j k t : ℝ} {X Y Z : Edge}
variable {F : Set ℝ} {Q W : Triple3} {n : ℕ}
variable {p q : Shape} {x y : Row}

/-- The pairwise distances in the order AB, BC, CA, at every physical time. -/
def History (D F : Set ℝ) (f g : ℝ → Triple3) :=
  D = F ∧ ∀ t ∈ D, distances (f t) = distances (g t)

/-- The value and derivatives up to n of each distance. No squared distances,
energy, angular momentum, velocities or direction measurements occur here. -/
def Observations (n : ℕ) (f g : ℝ → Triple3) :=
  ∀ i ≤ n,
    iteratedDeriv i (fun t => ‖(f t).2.1-(f t).1‖) 0 =
      iteratedDeriv i (fun t => ‖(g t).2.1-(g t).1‖) 0 ∧
    iteratedDeriv i (fun t => ‖(f t).2.2-(f t).2.1‖) 0 =
      iteratedDeriv i (fun t => ‖(g t).2.2-(g t).2.1‖) 0 ∧
    iteratedDeriv i (fun t => ‖(f t).1-(f t).2.2‖) 0 =
      iteratedDeriv i (fun t => ‖(g t).1-(g t).2.2‖) 0

lemma sqrt_row {X Y : Edge} (hx : 0 < X.row.s 0)
    (hs : Same n X.row.s Y.row.s) :
    Same n (fun t => ‖X.q t‖) (fun t => ‖Y.q t‖) := by
  simpa only [Edge.row,Real.sqrt_sq (norm_nonneg _)] using hs.root hx

lemma observe (P : Dynamics T i j k (observed f))
    (h : Three n (observed f) (observed g)) : Observations n f g := by
  have ha := sqrt_row P.first.pos h.a
  have hb := sqrt_row P.second.pos h.b
  have hc := sqrt_row P.third.pos h.c
  exact fun m hm => ⟨ha.jets _ hm,hb.jets _ hm,hc.jets _ hm⟩

lemma convert_obs (H : Dynamics T i j k (observed f))
    (K : Dynamics T i j k (observed g))
    (h : Observations n f g) : Three n (observed f) (observed g) := by
  have r := (H.regular n).1.sizes
  have s := (K.regular n).1.sizes
  have hh {x y : Trace} (a : Same n x x) (b : Same n y y)
      (he : ∀ m ≤ n, iteratedDeriv m x 0 = iteratedDeriv m y 0) :
      Same n (fun t => x t ^ 2) (fun t => y t ^ 2) :=
    Same.sq ⟨a.left,b.left,he⟩
  exact ⟨hh (sqrt_row H.first.pos r.a) (sqrt_row K.first.pos s.a) (fun m hm => (h m hm).1),
    hh (sqrt_row H.second.pos r.b) (sqrt_row K.second.pos s.b) (fun m hm => (h m hm).2.1),
    hh (sqrt_row H.third.pos r.c) (sqrt_row K.third.pos s.c) (fun m hm => (h m hm).2.2)⟩

lemma size_from_lengths (M : Masses) (e : distances P = distances Q) :
    M.spread P = M.spread Q := by
  simp only [distances,Prod.mk.injEq] at e
  simp only [Masses.spread,Masses.relative,real_inner_self_eq_norm_sq,
    norm_sub_rev P.2.2 P.1,norm_sub_rev Q.2.2 Q.1,e.1,e.2.1,e.2.2]

theorem History.tests (h : History D F f g) (H : MaximalFlight M P V D f)
    (n : ℕ) : Observations n f g := by
  have hm := H.flight.isOpen.mem_nhds H.flight.origin
  have hh (u : ℝ × ℝ × ℝ → ℝ) :
      (fun t => u (distances (f t))) =ᶠ[𝓝 (0:ℝ)] fun t => u (distances (g t)) :=
    eventually_of_mem hm fun t ht => congrArg u (h.2 t ht)
  exact fun i _ => ⟨(hh Prod.fst).iteratedDeriv_eq i,
    (hh fun x => x.2.1).iteratedDeriv_eq i,(hh fun x => x.2.2).iteratedDeriv_eq i⟩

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

/-- All three squared distances coincide. -/
def Equilateral (P : Triple3) : Prop :=
  ‖P.2.1-P.1‖^2 = ‖P.2.2-P.2.1‖^2 ∧
    ‖P.2.2-P.2.1‖^2 = ‖P.1-P.2.2‖^2

/-- The rates of change of the three squared distances coincide at launch. -/
def EqualRates (f : ℝ → Triple3) : Prop :=
  deriv (fun t => ‖(f t).2.1-(f t).1‖^2) 0 =
    deriv (fun t => ‖(f t).2.2-(f t).2.1‖^2) 0 ∧
  deriv (fun t => ‖(f t).2.2-(f t).2.1‖^2) 0 =
    deriv (fun t => ‖(f t).1-(f t).2.2‖^2) 0

end ThreeBody.Space.Sides
