module

public import Tilt.Instant
public import Tilt.Transform
public import Tilt.Conserved

/-! Kinematic interpretation of symmetries and their action on an entire
connected trajectory. -/
@[expose] public section
noncomputable section
namespace Tilt
open Set Filter Topology
open scoped Matrix

variable {M : System} {I : Set ℝ} {q v : ℝ → Q ℝ} {u : ℝ} {i j : Idx}
  {L : V ℝ} {x : Q ℝ} {b : Bool} {r : ℝ}

theorem flat_iff : comp x L = 0 ↔ Sym L true 0 0 x := by
  constructor
  · intro e k
    have d : x k ⬝ᵥ L = 0 := congrFun e k
    simp [move,mirror,d]
  · intro a
    funext k
    change x k ⬝ᵥ L = 0
    by_cases h : L=0
    · rw [h,dotProduct_zero]
    have g := a k
    rw [Equiv.swap_self,Equiv.refl_apply] at g
    have u : (2*(x k ⬝ᵥ L)/(L ⬝ᵥ L)) • L = 0 := sub_eq_self.mp g
    have d := (smul_eq_zero.mp u).resolve_right h
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp d).resolve_right (dot_pos h).ne')).resolve_left
      (by norm_num)

theorem Sym.equal_lengths (s : Sym L b i j x) (k : Idx) (ki : k ≠ i) (kj : k ≠ j) :
    len (x i - x k) = len (x j - x k) := by
  rw [← move_length L _ b,move_sub,s,s,Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne ki kj]

def Flat (M : System) (I : Set ℝ) (q v : ℝ → Q ℝ) (L : V ℝ) : Prop :=
  ∀ t ∈ I, comp (M.centered (q t)) L = 0 ∧ comp (M.centered (v t)) L = 0

def Isosceles (M : System) (I : Set ℝ) (q v : ℝ → Q ℝ) (L : V ℝ) : Prop :=
  ∃ (i j : Idx) (b : Bool), i ≠ j ∧ M.m i = M.m j ∧ ∀ t ∈ I,
    Sym L b i j (M.centered (q t)) ∧ Sym L b i j (M.centered (v t)) ∧
    ∀ k, k ≠ i → k ≠ j → len (q t i - q t k) = len (q t j - q t k)

theorem Physical.flat (p : Physical M I q v) (hu : u ∈ I)
    (a : comp (M.centered (q u)) L = 0) (c : comp (M.centered (v u)) L = 0) :
    Flat M I q v L := by
  have h := p.centered.propagate hu rfl (flat_iff.mp a) (flat_iff.mp c)
  exact fun t ht => ⟨flat_iff.mpr (h t ht).1,flat_iff.mpr (h t ht).2⟩

theorem Physical.isosceles (p : Physical M I q v) (hu : u ∈ I)
    (w : MirrorPair M L (M.centered (q u)) (M.centered (v u))) :
    Isosceles M I q v L := by
  obtain ⟨i,j,b,n,m,a,c⟩ := w
  have h := p.centered.propagate hu m a c
  refine ⟨i,j,b,n,m,fun t ht => ⟨(h t ht).1,(h t ht).2,?_⟩⟩
  intro k ki kj
  simpa only [M.difference] using (h t ht).1.equal_lengths k ki kj

/-- A fixed inclination even on a short open subarc forces the classification
on the entire collision-free interval. Only one noncollinear instant is required. -/
theorem Physical.local_classification (p : Physical M I q v) (hu : u ∈ I)
    (hl : M.angular (q u) (v u) ≠ 0) (hn : plane (q u) ≠ 0)
    (fixed : ∀ᶠ t in 𝓝 u, Inclined r (M.angular (q t) (v t)) (plane (q t))) :
    (r = 1 ∧ Flat M I q v (M.angular (q u) (v u))) ∨
    (r = 0 ∧ Isosceles M I q v (M.angular (q u) (v u))) := by
  rcases p.instant hu hl hn fixed with ⟨h,a,c⟩|⟨h,w⟩
  · exact Or.inl ⟨h,p.flat hu a c⟩
  · exact Or.inr ⟨h,p.isosceles hu w⟩

theorem Physical.classification (p : Physical M I q v) (hu : u ∈ I)
    (hl : M.angular (q u) (v u) ≠ 0) (hn : plane (q u) ≠ 0)
    (fixed : ∀ t ∈ I, plane (q t) ≠ 0 →
      Inclined r (M.angular (q u) (v u)) (plane (q t))) :
    (r = 1 ∧ Flat M I q v (M.angular (q u) (v u))) ∨
    (r = 0 ∧ Isosceles M I q v (M.angular (q u) (v u))) := by
  apply p.local_classification hu hl hn
  have a : ∀ᶠ t in 𝓝 u, t ∈ I := p.open_time.mem_nhds hu
  have n := (cont_plane (p.first _ hu).continuousAt).eventually_ne hn
  filter_upwards [a,n] with t h k
  rw [p.conserved hu h]
  exact fixed _ h k

end Tilt
