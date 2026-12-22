import GapWindows
import CycleOutcomeCriterion
import Mathlib.Tactic.Linarith

/-! Two arbitrarily prescribed open windows suffice to witness the failure
of a common gap mode on a scalene escape. -/
namespace Three.GapModes
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Trace Filter Topology

variable {m : Data} {I J K : Set ℝ} {p v : ℝ → Triple} {b : Point} {s : ℝ}

/-- A single pair of labels works for the entire orbit. -/
def tied (I : Set ℝ) (p : ℝ → Triple) :=
  ∃ e f : Edge, e ≠ f ∧ ∀ t ∈ I, RealPhase.dist (p t).pair e = RealPhase.dist (p t).pair f

private def axis : Edge → Fin 2 → ℝ
  | .x => ![0,1]
  | .y => ![1,0]
  | .z => ![1,-1]

private def transverse (m : Data) : Edge → Fin 2 → ℝ
  | .x => ![m.m₁+m.m₂,-m.m₁]
  | .y => ![-m.m₃,m.m₂+m.m₃]
  | .z => ![m.m₃,m.m₁]

open Matrix

def commonBasis (m : Data) (J : Set ℝ) (p : ℝ → Triple) :=
  ∃ x y : Fin 2 → ℝ, x 0 * y 1 ≠ x 1 * y 0 ∧
    ∀ t ∈ J, ∃ r s : ℝ, block m (p t) *ᵥ x = r • x ∧ block m (p t) *ᵥ y = s • y

lemma commonBasis.line (h : commonBasis m J p) : commonLine m J p := by
  obtain ⟨x,y,d,g⟩ := h
  refine ⟨x, fun e => d (by simp [e]), fun t i => ?_⟩
  obtain ⟨r,_,a,_⟩ := g t i
  exact ⟨r,a⟩

private lemma axes (m : Data) (b : Edge) :
    axis b 0 * transverse m b 1 ≠ axis b 1 * transverse m b 0 := by
  have h₁ := m.h₁
  have h₂ := m.h₂
  have h₃ := m.h₃
  cases b <;> simp [axis, transverse] <;> linarith

lemma tied.basis (h : tied I p) (m : Data) (u : J ⊆ I) : commonBasis m J p := by
  obtain ⟨e,f,ne,g⟩ := h
  obtain ⟨b,hb⟩ := Axial.other ne
  refine ⟨axis b, transverse m b, axes m b, fun t i => ?_⟩
  have a : weight (p t) (Axial.left b) = weight (p t) (Axial.right b) := by
    rcases hb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rw [weight, weight, g t (u i)]
  let M := m.m₁+m.m₂+m.m₃
  let μ := Jacobi.opposite m b
  let w := weight (p t) (Axial.left b)
  refine ⟨-m.G * M * w, -m.G * ((M-μ) * weight (p t) b + μ * w), ?_⟩
  unfold M μ w
  cases b <;> simp only [Axial.left, Axial.right] at a <;> constructor <;>
    funext k <;> fin_cases k <;>
    simp [axis, transverse, block, Axial.left, Jacobi.opposite, mulVec, dotProduct,
      Fin.sum_univ_two, a] <;> ring

lemma tied_iff (c : m.CartesianMotion I p v) (i : s ∈ I) :
    tied I p ↔ ∃ e, IsoCartesian.test m e (p s,v s) := by
  constructor
  · rintro ⟨e,f,ne,h⟩
    obtain ⟨b,hb⟩ := Axial.other ne
    refine ⟨b,(IsoCartesian.fixed_iff (t := b) c i).mp ?_⟩
    rintro _ ⟨t,k,rfl⟩
    change RealPhase.dist (p t).pair (Axial.left b) = RealPhase.dist (p t).pair (Axial.right b)
    rcases hb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h t k
    exact (h t k).symm
  rintro ⟨e,h⟩
  exact ⟨Axial.left e, Axial.right e, by cases e <;> decide,
    fun t k => (IsoCartesian.fixed_iff (t := e) c i).mpr h (p t,v t) (holds k)⟩

variable (c : m.CartesianMotion I p v) (j : ∀ᶠ t in atTop, t ∈ I)
    (a : CycleTips.ordinary b) (l : Tendsto (fun t => t⁻¹ • (p t).pair) atTop (𝓝 b))
include c j a l

/-- The height obstruction works also for the planar slice and zero spin. -/
theorem independent (h : ¬tied I p) : freeSides I p := by
  obtain ⟨⟨_,⟨t,i,rfl⟩,area⟩,_⟩ :=
    CycleShape.represented j a l (Set.Subset.refl (arc I p v))
  have no : ¬m.isosceles (arc I p v) := by
    rintro ⟨e,f,d,_,g⟩
    exact h ⟨e,f,d,fun _ k => (g _ (holds k)).1⟩
  intro f eq
  by_contra ne
  have rel : Shape.lengths (arc I p v) := by
    refine ⟨f,ne,?_⟩
    rintro _ ⟨u,k,rfl⟩
    exact eq u k
  exact CycleHeight.free c i j a l (VelocityGap.arc_finite c i area rel no).2.1

/-- On a scalene escape, exactly the equilateral comparison configurations
commute with an entire open window. -/
theorem compare_iff (h : CycleOutcome.scalene I p)
    (oj : IsOpen J) (uj : J ⊆ I) (nj : J.Nonempty) (q : Triple) :
    (∀ t ∈ J, Commute (block m q) (block m (p t))) ↔
      ∀ e f, RealPhase.dist q.pair e = RealPhase.dist q.pair f := by
  have i := nj.choose_spec
  have no : ¬tied I p := fun e =>
    (CycleOutcome.launch c (uj i)).mp h ((tied_iff c (uj i)).mp e)
  exact reference c (independent c j a l no) oj uj nj q

/-- The two windows can be disjoint, arbitrarily short, or identical. -/
theorem witness (h : ¬tied I p)
    (oj : IsOpen J) (uj : J ⊆ I) (nj : J.Nonempty)
    (ok : IsOpen K) (uk : K ⊆ I) (nk : K.Nonempty) :
    ∃ s ∈ J, ∃ t ∈ K, 0 < (bracket m (p s) (p t)).det :=
  windows c (independent c j a l h) oj uj nj ok uk nk

theorem classify (oj : IsOpen J) (uj : J ⊆ I) (nj : J.Nonempty) :
    (∀ s ∈ J, ∀ t ∈ J, Commute (block m (p s)) (block m (p t))) ↔ tied I p := by
  refine ⟨fun h => ?_,fun q _ i _ k => (q.basis m uj).line.commute i k⟩
  by_contra ne
  obtain ⟨s,i,t,k,d⟩ := witness c j a l ne oj uj nj oj uj nj
  exact (positive_iff _ _ _).mp d ((commute_iff _ _ _).mp (h s i t k))

theorem launch (i : s ∈ I) (oj : IsOpen J) (uj : J ⊆ I) (nj : J.Nonempty) :
    commonLine m J p ↔ ∃ e, IsoCartesian.test m e (p s,v s) := by
  rw [← tied_iff c i]
  exact ⟨fun h => (classify c j a l oj uj nj).mp (fun _ x _ y => h.commute x y),
    fun h => (h.basis m uj).line⟩

theorem diagonalize (oj : IsOpen J) (uj : J ⊆ I) (nj : J.Nonempty) :
    commonBasis m J p ↔ tied I p :=
  ⟨fun h => (classify c j a l oj uj nj).mp (fun _ x _ y => h.line.commute x y),
   fun h => h.basis m uj⟩

end
end Three.GapModes
