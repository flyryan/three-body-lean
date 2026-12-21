module

public import LineBridge.Reflection

@[expose] public section
noncomputable section
namespace LineBridge
open scoped Matrix Classical

open Four LinePencil LineSign
open LineSign.Pencil (atPoint)
variable {U V : ℝ}

open Tilt Horizon Beam Strait Firth Set Filter Topology
variable {m : Label→ℝ} {Q V₀ : ℝ→Four.Row Label ℝ} {u b : Four.Row Label ℝ}
  {I : Set ℝ} {o : Label} {x y z : Tilt.V ℝ} {α β γ μ ν : ℝ} {σ : Equiv.Perm Label}
  {D η δ p t ρ ζ : ℝ}
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))

/-- Recover the sign of the central coefficient in the order in use. -/
lemma as_central (s : Separate m I Q V₀ u) (l : Gives m Q u b)
    (h : CenteredLine m u μ) (e : Alignment u b o x y z α β γ)
    (r : StrictMono (axis u o x ∘ σ)) :
    EqualStep.Central m I Q V₀ u b (-μ/2) := by
  have f:=LinePencil.inward r ((contraction h e).permute σ) (fun i=>s.run.mass (σ i))
  refine ⟨s,half_pos f,?_,l⟩
  rwa [show -(2*(-μ/2))=μ by ring]

lemma hand (s : Separate m I Q V₀ u) (l : Gives m Q u b)
    (flat : ∀ᶠ t in atTop,leanOn (Q t)) (np : ¬Plane I Q)
    (h : CenteredLine m u μ) (e : Alignment u b o x y z α β γ)
    (v : 4*β^2=3) : Chords.LocalAffine I Q := by
  obtain ⟨x₀,z₀,β₀,σ,k,e₀,d,a⟩:=LinePencil.order e s.away
  have w : 4*β₀^2=3 := by rcases k with rfl|rfl <;> nlinarith
  have r : Regular 3 β₀:=LinePencil.small_regular (by intro i;norm_num [i] at w) (by linarith)
  rcases LinePencil.direction s l flat h e₀ np r σ d a with
      ⟨r₁,r₂,p⟩|⟨_,_,_,_,_,_,choice⟩
  · exact affine_of_echo (σ:=σ) s l p (equal_edges e₀.initial r₁ r₂) (equal_edges e₀.rate r₁ r₂)
  exact False.elim (choice_impossible (as_central s l h e₀ d) flat e₀ choice (.inr (.inr w)))

/-- For every signed shear except 0 and ±1/2, the full motion
locally preserves fixed affine coordinates. -/
theorem affine (s : Separate m I Q V₀ u) (l : Gives m Q u b)
    (flat : ∀ᶠ t in atTop,leanOn (Q t)) (np : ¬Plane I Q) (a : Slope u b β)
    (j : β≠0) (k : 4*β^2≠1) : Chords.LocalAffine I Q := by
  by_cases v : 4*β^2=3
  · obtain ⟨o,x,y,z,α,γ,e⟩:=a
    by_cases w : Beam.Independent m u
    · have r : Straight u :=
        ⟨x,fun i=>by have g:=e.orthogonal.en;rw [i,zero_dotProduct] at g;exact zero_ne_one g,
          fun i j=>⟨_,e.line i j⟩⟩
      exact Beam.affinity o s flat np r w
    unfold Beam.Independent at w
    obtain ⟨μ,r⟩:=not_not.mp w
    exact hand s l flat np (μ:=μ) r e v
  exact LineMoment.affine s flat np l a (not_or.mpr ⟨j,not_or.mpr ⟨k,v⟩⟩)

end LineBridge
