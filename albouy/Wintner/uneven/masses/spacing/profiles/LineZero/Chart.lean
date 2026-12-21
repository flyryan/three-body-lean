module

public import LineZero.Count
public import LineNormal.Physical

@[expose] public section
noncomputable section
namespace LineZero
open scoped Matrix Classical
open Four Beam LineGuard Strait
variable {m X Y Z : Label → ℝ} {u v t s l n k : ℝ}
open EqualStep Tilt Horizon Set Filter Topology LinePencil
variable {I : Set ℝ} {Q V₀ : ℝ→Four.Row Label ℝ} {U B : Four.Row Label ℝ}
  {x y z : Tilt.V ℝ} {α γ ν σ p δ : ℝ}

open LineBasis
lemma turn (fr : Oblique U B x y z σ α 0 γ u v)  :
    ∃ x' z' b, Alignment U B 0 x' y z' α b γ ∧ b=0 ∧
      ∀ i,axis U 0 x' i=|σ| *sites u v i := by
  rcases fr.ne.lt_or_gt with f|f
  · refine ⟨-x,-z,-(0:ℝ),flip_frame fr.toAlignment,neg_zero,fun i=>?_⟩
    rw [abs_of_neg f,neg_mul,←fr.coord]
    simp [axis,dotProduct_neg]
  exact ⟨_,_,_,fr.toAlignment,rfl,fun i=>by rw [abs_of_pos f,fr.coord]⟩

lemma outside (s : 2<u) (r : u<v) (d : 2≤v-u)
    (n : ¬LineCensus.PairedOrder m)
    (hc : Central m I Q V₀ U B ν) (flat : ∀ᶠ t in atTop,leanOn (Q t))
    (fr : Oblique U B x y z σ α 0 γ u v)

    (j : δ≠0) (eq : ∀ i,axis B 0 y i=p*sites u v i+shape δ t i)
    (a : admits (LineGuard.mass m) u v (t/δ)) :
    LineBasis.angle (LineGuard.mass m) u v (t/δ)≠0 := by
  intro b
  rcases ordered_flat s r (scaled_pos hc.run.mass) (fr.eq hc.inward) d a b with
      l | ⟨b,c,k,g,D,w,e⟩
  · exact no_pair (hc.run.mass 0) n l
  obtain ⟨x₀,z₀,b₀,f,q,l⟩:=turn fr
  have i (i : Label) : axis B 0 y i=p*sites u v i+δ*shape 1 (t/δ) i := by
    rw [eq]
    rcases LinePencil.labels i with rfl|rfl|rfl|rfl <;>
      simp [shape,mul_div_cancel₀ t j]
  have k:=transport e (abs_pos.mpr fr.ne) (scale_pos (hc.run.mass 0)) j l i
    (recover (hc.run.mass 0))
  exact LineBridge.choice_impossible (σ:=Equiv.refl Label) hc flat f k (.inl q)


/-- The two eigenlines of the first moment are both impossible on this
branch. At either of them the fifth order equation loses the pitch and
requires a second vanishing moment. -/
lemma off (a : 2<u) (b : u<v) (d : 2≤v-u) (n : ¬LineCensus.PairedOrder m)
    (hc : Central m I Q V₀ U B ν) (flat : ∀ᶠ t in atTop,leanOn (Q t))
    (fr : Oblique U B x y z σ α 0 γ u v)
    (eq : ∀ i,axis B 0 y i=p*sites u v i+shape δ t i) :
    let E:=point δ t
    LineGuard.bend (sites u v) (shape E.1 E.2)
      (gravity (LineGuard.mass m) (sites u v))≠0 := by
  have k:=scaled_pos hc.run.mass
  have f:=portrait_family hc flat fr eq
  let ω:=unit δ t
  have z:ω≠0:=unit_ne f.depth
  have r:=((f.adjust (inv_ne_zero z)).low (fr.eq hc.inward)).2.1
  rw [inv_mul_eq_div,inv_mul_eq_div,inv_mul_eq_div] at r
  dsimp only [point]
  by_cases e:δ=0
  · subst δ
    have j:=f.depth.resolve_left (not_not.mpr rfl)
    simp only [unit,ite_true,zero_div,div_self j]
    exact (tip_negative (k 3) a b).ne
  change (1-4*(0:ℝ)^2)*_+_/_=0 at r
  simp only [ω,unit,e,ite_false,div_self e] at r ⊢
  intro i
  rw [i, LineGuard.knot] at r
  apply outside a b d n hc flat fr e eq i
  rw [LineBasis.angle,same_angle]
  linarith

end LineZero
