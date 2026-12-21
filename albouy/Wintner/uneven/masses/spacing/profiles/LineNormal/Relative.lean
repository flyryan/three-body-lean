module

public import LineNormal.Intercept

@[expose] public section
noncomputable section
namespace LineNormal
open scoped Matrix Classical
open Four Tilt Horizon Strait Set Filter Topology Beam
open LineGuard EqualStep
variable {m : Label → ℝ} {I : Set ℝ} {Q V₀ : ℝ → Row Label ℝ} {U B : Row Label ℝ}
  {x y z : V ℝ} {α β γ u v ν σ p δ t : ℝ}


namespace Shift
variable (S : Shift)

def center (m : Label→ℝ) (U B : Row Label ℝ) : Shift :=
  { S with
    base := -(S.c^2 • S.R (B 0) + (S.delay * S.c⁻¹) • S.R (U 0) +
      Real.log (S.c^3) • (S.c^2 • S.R (Four.force m U 0)))
    drift := -(S.c⁻¹ • S.R (U 0)) }

lemma vel_center (i : Label) : (S.center m U B).vel U i=S.c⁻¹ • S.R (U i-U 0) := by
  rw [map_sub,smul_sub]; rfl

lemma intercept_center (i : Label) :
    (S.center m U B).intercept m U B i =
      S.c^2 • S.R (B i-B 0) +
      (S.delay * S.c⁻¹) • S.R (U i-U 0) +
      Real.log (S.c^3) • (S.c^2 • S.R (Four.force m U i-Four.force m U 0)) := by
  simp only [intercept,center,map_sub,smul_sub]
  abel

lemma final (s : Separate m I Q V₀ U) (l : Gives m Q U B) :
    ∃ a, ∀ b≥a, Separate m (Ioi b) (S.posAt Q) (S.velAt V₀) (S.vel U) := by
  obtain ⟨a,h⟩:=eventually_atTop.mp (S.later.eventually s.late)
  exact ⟨a,fun b r=>⟨S.run s.run (fun t k=>h _ (r.trans k.le)),eventually_gt_atTop b,
    S.apart s.away _ (inv_pos.mpr S.pos),scaled (S.data l)⟩⟩

end Shift

/-- The argument concerns the whole late motion, including all its velocities. -/
def Matches (Q V₀ q w : ℝ→Row Label ℝ) : Prop :=
  ∃ S : Shift, ∀ᶠ t in atTop,S.posAt Q t=q t ∧ S.velAt V₀ t=w t

def Model (m : Label → ℝ) (U B : Row Label ℝ) (q w : ℝ→Row Label ℝ) : Prop :=
  Gives m q U B ∧ ∃ a,∀ b≥a, Separate m (Ioi b) q w U

lemma unique_tail {q w : ℝ→Row Label ℝ} {U' B' : Row Label ℝ}
    (s : Separate m I Q V₀ U) (l : Gives m Q U B) (S : Shift)
    (hu : S.vel U=U') (hb : S.intercept m U B=B')
    (h : Model m U' B' q w) : Matches Q V₀ q w := by
  subst U' B'
  obtain ⟨a,e⟩:=S.final s l
  obtain ⟨r,b,g⟩:=h
  refine ⟨S,?_⟩
  filter_upwards [eventually_gt_atTop (max a b)] with t k
  exact (e _ (le_max_left a b)).unique (g _ (le_max_right a b)) (S.data l) r t k

end LineNormal
