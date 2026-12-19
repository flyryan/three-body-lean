module

public import Four.Plane
public import Tilt.Instant

/-! Evaluating a physical trajectory in the smooth field near one instant. -/
@[expose] public section
noncomputable section
namespace Four
open Tilt Filter Set Topology
open scoped Matrix ContDiff
variable {ι : Type} {C : Clock} {m : ι → ℝ} {I : Set ℝ} {q v : ℝ → Row ι ℝ}
  {x y : Row ι C.FieldAt}

def Rows (C : Clock) (q : ℝ → Row ι ℝ) (x : Row ι C.FieldAt) :=
  ∀ i, C.Vec (fun t => q t i) (x i)

variable [Fintype ι]

theorem Rows.of_smooth (h : ∀ᶠ t in C.atU, ContDiffAt ℝ ∞ q t) :
    ∃ x, Rows C q x := by
  have g (i j) : C.Good (fun t => q t i j) :=
    h.mono fun _ c => contDiffAt_pi.mp (contDiffAt_pi.mp c i) j
  exact ⟨fun i j => C.val _ (g i j), fun _ _ => rfl⟩

theorem Rows.diff (a : Rows C q x) (b : Rows C v y)
    (h : ∀ᶠ t in C.atU, ContDiffAt ℝ ∞ q t)
    (d : ∀ᶠ t in C.atU, HasDerivAt q (v t) t) :
    ∀ i, diffV C.tick (x i) = y i := by
  intro i
  ext j
  have g : C.Good (fun t => q t i j) :=
    h.mono fun _ c => contDiffAt_pi.mp (contDiffAt_pi.mp c i) j
  have r : C.val _ g = x i j := Subtype.ext (a i j)
  have u : ∀ᶠ t in C.atU, HasDerivAt (fun s => q s i j) (v t i j) t :=
    d.mono fun _ c => hasDerivAt_pi.mp (hasDerivAt_pi.mp c i) j
  rw [diffV_apply,← r]
  exact (C.tick_val g u).trans (b i j)


omit [Fintype ι] in
theorem vec_sum (h : Rows C q x) (s : Finset ι) :
    C.Vec (fun t => ∑ i ∈ s, q t i) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty];exact .zero C
  | @insert i s n ih =>
    simp only [Finset.sum_insert n]
    exact (h i).add ih

theorem Rows.force (a : Rows C q x) (m : ι → ℝ) :
    Rows C (fun t => Four.force m (q t)) (Four.force (fun i => C.embed (m i)) x) := by
  intro i
  apply vec_sum (q:=fun t j =>
    (m j*(len (q t j-q t i))⁻¹ ^ 3) • (q t j-q t i))
    (x:=fun j => (C.embed (m j)*(len (x j-x i))⁻¹ ^ 3) • (x j-x i))
  intro j
  exact ((a j).sub (a i)).scale ((C.reads_real (m j)).mul
    (((a j).sub (a i)).length.inv.pow 3))

theorem Physical.field (p : Physical m I q v) (t : C.instant ∈ I) :
    ∃ x y, Rows C q x ∧ Rows C v y ∧ (∀ i, diffV C.tick (x i) = y i) ∧
      Flow C.tick x (fun i => C.embed (m i)) := by
  have h : ∀ᶠ t in C.atU, t ∈ I := C.near (p.open_time.mem_nhds t)
  have cq := h.mono fun _ w => (p.smooth w).1
  have cv := h.mono fun _ w => (p.smooth w).2
  obtain ⟨x,a⟩ := Rows.of_smooth cq
  obtain ⟨y,b⟩ := Rows.of_smooth cv
  have f := a.diff b cq (h.mono p.first)
  refine ⟨x,y,a,b,f,fun i => lift_pos (F:=C.FieldAt) (p.mass i),fun _ => C.constants _,?_,?_⟩
  · have c := (p.first _ t).continuousAt
    exact fun i j n => (a i).ne (a j) (p.apart _ t i j n) (continuousAt_pi.mp c i)
      (continuousAt_pi.mp c j)
  intro i
  rw [f]
  exact b.diff (a.force m) cv (h.mono p.second) i

end Four
