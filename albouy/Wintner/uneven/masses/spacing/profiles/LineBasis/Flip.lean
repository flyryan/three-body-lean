module

public import LineBasis.Flat

@[expose] public section
noncomputable section
namespace LineBasis
open scoped Matrix Classical
open Four LineJet Beam
open LineGuard EqualStep


variable {m : Label→ℝ} {u v l a β δ t p g : ℝ}

open Strait Tilt Horizon LinePencil Set Filter
variable {I : Set ℝ} {Q V : ℝ→Four.Row Label ℝ} {U B : Four.Row Label ℝ}
  {x y z : Tilt.V ℝ} {α γ ν σ : ℝ}

lemma scale_pos (h : 0<m 0) : 0<LineGuard.factor m := div_pos h (by norm_num)
lemma scaled_pos (h : ∀ i, 0<m i) : ∀ i,0<LineGuard.mass m i :=
  fun i=>div_pos (h i) (scale_pos (h 0))

lemma recover (h : 0<m 0) (i : Label) :
    m i=LineGuard.factor m * LineGuard.mass m i := by
  unfold LineGuard.mass
  exact (mul_div_cancel₀ _ (scale_pos h).ne').symm

lemma no_pair (h : 0<m 0) (p : ¬ LineCensus.PairedOrder m) :
    ¬ LineCensus.PairedOrder (LineGuard.mass m) := by
  rintro ⟨d,e⟩
  apply p
  exact ⟨by rw [recover h 0,recover h 3,d],by rw [recover h 1,recover h 2,e]⟩

lemma turn (fr : Oblique U B x y z σ α β γ u v) (h : 4*β^2=1) :
    ∃ x' z' b, Alignment U B 0 x' y z' α b γ ∧ 4*b^2=1 ∧
      ∀ i,axis U 0 x' i=|σ| *sites u v i := by
  rcases fr.ne.lt_or_gt with f|f
  · refine ⟨-x,-z,-β,flip_frame fr.toAlignment,by rw [neg_sq,h],fun i=>?_⟩
    rw [abs_of_neg f,neg_mul,←fr.coord]
    simp [axis,dotProduct_neg]
  exact ⟨_,_,_,fr.toAlignment,h,fun i=>by rw [abs_of_pos f,fr.coord]⟩

lemma outside (s : 2<u) (r : u<v) (d : 2≤v-u)
    (n : ¬LineCensus.PairedOrder m)
    (hc : Central m I Q V U B ν) (flat : ∀ᶠ t in atTop,leanOn (Q t))
    (fr : Oblique U B x y z σ α β γ u v)
    (h : 4*β^2=1)
    (j : δ≠0) (eq : ∀ i,axis B 0 y i=p*sites u v i+shape δ t i)
    (a : admits (LineGuard.mass m) u v (t/δ)) :
    angle (LineGuard.mass m) u v (t/δ)≠0 := by
  intro b
  rcases ordered_flat s r (scaled_pos hc.run.mass) (fr.eq hc.inward) d a b with
      l | ⟨b,c,k,g,D,w,e⟩
  · exact no_pair (hc.run.mass 0) n l
  obtain ⟨x₀,z₀,b₀,f,q,l⟩:=turn fr h
  have i (i : Label) : axis B 0 y i=p*sites u v i+δ*shape 1 (t/δ) i := by
    rw [eq]
    rcases LinePencil.labels i with rfl|rfl|rfl|rfl <;>
      simp [shape,mul_div_cancel₀ t j]
  have k:=transport e (abs_pos.mpr fr.ne) (scale_pos (hc.run.mass 0)) j l i
    (recover (hc.run.mass 0))
  exact LineBridge.choice_impossible (σ:=Equiv.refl Label) hc flat f k (.inr (.inl q))

end LineBasis
