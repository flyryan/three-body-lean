module

public import LineMoment.Directions
public import Firth.Answer

@[expose] public section
noncomputable section
namespace LineMoment
open Four Tilt Horizon Beam Strait Firth Set Filter Topology
open scoped Matrix Classical
variable {m : Label → ℝ} {q v : ℝ → Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {o : Label} {x y z : V ℝ} {α β γ G μ : ℝ}

/-- Only five signed values, or three magnitudes. -/
def exceptional (β : ℝ) : Prop := β=0 ∨ 4*β^2=1 ∨ 4*β^2=3

lemma first_four (β : ℝ) :
    front β 1= -3*β ∧ front β 2=3/2*(4*β^2-1) ∧
      front β 3= -5/2*β*(4*β^2-3) := by
  norm_num [front,wave,Strait.weight]
  constructor <;> ring

lemma regular_iff : Regular 4 β ↔ ¬exceptional β := by
  obtain ⟨e,g,k⟩:=first_four β
  have h₀ : front β 1≠0 ↔ β≠0 := by rw [e];simp
  have h₁ : front β 2≠0 ↔ 4*β^2≠1 := by
    rw [g]
    norm_num [sub_eq_zero]
  have h₂ : front β 3≠0 ↔ β≠0 ∧ 4*β^2≠3 := by
    rw [k]
    norm_num [sub_eq_zero]
  constructor
  · intro r
    rintro (b|b|b)
    · exact h₀.mp (r 1 (by decide)) b
    · exact h₁.mp (r 2 (by decide)) b
    · exact (h₂.mp (r 3 (by decide))).2 b
  intro ne i hi
  change front β i≠0
  have a : β≠0:=fun s=>ne (.inl s)
  have w : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases w with rfl|rfl|rfl|rfl
  · rw [first_front];exact one_ne_zero
  · exact h₀.mpr a
  · exact h₁.mpr (fun s=>ne (.inr (.inl s)))
  · exact h₂.mpr ⟨a,fun s=>ne (.inr (.inr s))⟩

lemma fixed_chart (s : Separate m I q v u) (l : Gives m q u b)
    (f : ∀ᶠ t in atTop,leanOn (q t)) (e : CenteredLine m u μ)
    (a : Alignment u b o x y z α β γ) (np : ¬Plane I q) (g : Regular 4 β) :
    Chords.LocalAffine I q := by
  obtain ⟨i,j,d⟩:=section_area s l np a.line a.orthogonal o
  have k:=cross_area d a.along
  have h : Plot (axis u o x) (axis b o y) (frame k) :=
    ⟨axial_axis a.line s.away o,(own k).1,(own k).2,k⟩
  obtain ⟨_,_,_,_,motion⟩:=Firth.compile s l f e a h
  have lower := (motion.build (N:=3) g).2
  have n := four_dirs s.run.mass h lower
  exact Firth.immutable s l f e a h (fun r hr=>g r (lt_of_lt_of_le hr n))

theorem affine (s : Separate m I q v u) (f : ∀ᶠ t in atTop,leanOn (q t))
    (np : ¬Plane I q) (l : Gives m q u b) (a : Slope u b β) (n : ¬exceptional β) :
    Chords.LocalAffine I q := by
  obtain ⟨o,x,y,z,α,γ,h⟩:=a
  by_cases w : Beam.Independent m u
  · have r : Straight u :=
      ⟨x,fun i=>by have v:=h.orthogonal.en;rw [i,zero_dotProduct] at v;exact zero_ne_one v,
        fun i j=>⟨_,h.line i j⟩⟩
    exact Beam.affinity o s f np r w
  unfold Beam.Independent at w
  obtain ⟨μ,r⟩:=not_not.mp w
  exact fixed_chart s l f (μ:=μ) r h np (regular_iff.mpr n)

end LineMoment
