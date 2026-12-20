module

public import Harbor.Transfer

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
def perpendicular (N : V ℝ) (Q : Row ι ℝ) : Prop :=
  ∀ i j,N ⬝ᵥ (Q i-Q j)=0

def flat (Q : Row ι ℝ) : Prop :=
  ∃ N:V ℝ,N≠0 ∧ perpendicular N Q

/-- An edge or a relative centre vector and its first two derivatives. -/
structure Arc (q : ℝ→Row ι ℝ) (x y z : ℝ→V ℝ) : Prop where
  smooth : ∀ᶠ t in atTop, ContDiffAt ℝ ∞ x t
  law : ∀ᶠ t in atTop, HasDerivAt x (y t) t ∧ HasDerivAt y (z t) t
  tangent : ∀ᶠ t in atTop,∀ N:V ℝ,perpendicular N (q t) → N ⬝ᵥ x t=0 ∧ N ⬝ᵥ z t=0

variable {x₀ x₁ x₂ y₀ y₁ y₂ : ℝ→V ℝ}

lemma Arc.read (s : Arc q x y z) (N : ∀ᶠ t in atTop, ContDiffAt ℝ ∞ n t)
    (a : ∀ᶠ t in atTop,perpendicular (n t) (q t)) :
    ∀ᶠ t in atTop,At n t (x t) (y t) (z t) := by
  have g:=s.tangent.and a
  exact transfer N s.law (g.mono fun _ h=>(h.1 _ h.2).1) (g.mono fun _ h=>(h.1 _ h.2).2)

lemma Arc.normal_smooth (s : Arc q x₀ x₁ x₂) (r : Arc q y₀ y₁ y₂) :
    ∀ᶠ t in atTop, ContDiffAt ℝ ∞ (normal x₀ y₀) t := by
  filter_upwards [s.smooth,r.smooth,eventually_gt_atTop (0:ℝ)] with t i j k
  exact smooth_normal i j k.ne'

lemma Arc.normal_axis (s : Arc q x₀ x₁ x₂) (r : Arc q y₀ y₁ y₂)
    (d : ∀ᶠ t in atTop,flat (q t)) :
    ∀ᶠ t in atTop,perpendicular (normal x₀ y₀ t) (q t) := by
  filter_upwards [s.tangent,r.tangent,d] with t i j h
  obtain ⟨n,e,g⟩:=h
  have a : n ⨯₃ (normal x₀ y₀ t)=0 := by
    rw [normal,cross_cross_eq_smul_sub_smul',dotProduct_comm _ n,
      dotProduct_smul,dotProduct_smul,(i _ g).1,(j _ g).1,smul_zero,zero_smul,zero_smul,sub_zero]
  obtain ⟨k,r⟩:=parallel e a
  intro l t'
  rw [r,smul_dotProduct,g l t',smul_zero]

end Harbor
