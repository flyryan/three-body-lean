module

public import LineBasis.Uniqueness
public import LineBridge.Results
public import LineCensus.Dichotomy

@[expose] public section
noncomputable section
namespace LineNormal
open scoped Matrix Classical
open Four Tilt Horizon Strait Set Filter Topology Beam
open LineGuard EqualStep
variable {m : Label → ℝ} {I : Set ℝ} {Q V₀ : ℝ → Row Label ℝ} {U B : Row Label ℝ}
  {x y z : V ℝ} {α β γ u v ν σ p δ t : ℝ}


lemma forward (k : Apart U) (o : InOrder U u v) (h : 2<u) (d : u<v)
    (e : Alignment U B 0 x y z α β γ) :
    ∃ x₀ z₀ β₀, Alignment U B 0 x₀ y z₀ α β₀ γ ∧ StrictMono (angle U x₀) := by
  have q:=o.frame k e.line e.orthogonal.en
  have a : StrictMono (sites u v) := LineOpen.increasing h d
  rcases lt_or_gt_of_ne q.ne with l|l
  · refine ⟨_,_,_,flip_frame e,?_⟩
    intro i j ij
    have w:=mul_lt_mul_of_neg_left (a ij) l
    rw [←q.coord,←q.coord] at w
    simp only [Beam.angle,dotProduct_neg,neg_lt_neg_iff]
    simp only [axis,sub_dotProduct] at w
    exact (sub_lt_sub_iff_right _).mp w
  refine ⟨_,_,_,e,?_⟩
  intro i j ij
  have w:=mul_lt_mul_of_pos_left (a ij) l
  rw [←q.coord,←q.coord] at w
  simp only [axis,sub_dotProduct] at w
  exact (sub_lt_sub_iff_right _).mp w

lemma toward (k : Separate m I Q V₀ U) (l : Gives m Q U B)
    (f : ∀ᶠ t in atTop, leanOn (Q t)) (np : ¬Plane I Q)
    (n : ¬LineCensus.PairedOrder m)
    (a : Alignment U B 0 x y z α β γ) (r : StrictMono (angle U x)) :
    ∃ ν, Central m I Q V₀ U B ν := by
  have s : Separate (fun i=>1*m i) I Q V₀ U:= by simpa using k
  have no : ¬Beam.Independent m U:= by
    intro hi
    have z:=Compass.required zero_lt_one k.run.mass s f np (by simpa using hi)
    exact n ((LineCensus.moves_iff a.line a.orthogonal.en r).mp z.moves).1
  unfold Beam.Independent at no
  obtain ⟨μ,d⟩:=not_not.mp no
  have g : StrictMono (axis U 0 x ∘ Equiv.refl Label):=by
    intro i j ij
    simp only [Function.comp_apply, Equiv.refl_apply, axis, sub_dotProduct,
      sub_lt_sub_iff_right]
    exact r ij
  exact ⟨_,LineBridge.as_central k l d a g⟩

lemma prepare (s : Separate m I Q V₀ U) (l : Gives m Q U B)
    (f : ∀ᶠ t in atTop, leanOn (Q t)) (np : ¬Plane I Q)
    (n : ¬LineCensus.PairedOrder m) (o : InOrder U u v) (h : 2<u) (d : u<v)
    (a : Slope U B β) (j : β≠0) :
    4*β^2=1 ∧ ∃ ν x y z σ α γ, Central m I Q V₀ U B ν ∧
      Oblique U B x y z σ α (1/2) γ u v := by
  obtain ⟨i,x,y,z,α,γ,e⟩:=a
  have A:=move_frame e
  obtain ⟨_,_,_,e₀,r⟩:=forward s.away o h d A
  have g : 4*β^2=1 := by
    by_contra b
    exact n (LineBridge.by_order zero_lt_one s.run.mass (by simpa using s) f np
      (by simpa using l) (β:=β) ⟨i,x,y,z,α,γ,e⟩ j b r).1
  obtain ⟨ν,hc⟩:=toward s l f np n e₀ r
  have alt : β=1/2 ∨ -β=1/2:=by
    apply or_iff_not_imp_left.mpr
    intro w
    exact sub_eq_zero.mp ((mul_eq_zero.mp
      (show (β-1/2)*(-β-1/2)=0 by linarith)).resolve_left (sub_ne_zero.mpr w))
  obtain ⟨x',z',b⟩ : ∃ x' z',Alignment U B 0 x' y z' α (1/2) γ:= by
    rcases alt with q|q
    · exact ⟨x,z,q ▸ A⟩
    · exact ⟨-x,-z,by rw [←q];exact flip_frame A⟩
  have t:=o.frame s.away b.line b.orthogonal.en
  generalize (axis U 0 x' 1 / 2)=r₀ at t
  obtain ⟨i,j,w⟩:=Firth.section_area s l np b.line b.orthogonal 0
  refine ⟨g,ν,x',y,z',_,α,γ,hc,b,t,by norm_num,?_⟩
  rintro ⟨k,hk⟩
  apply w
  simp only [area,b.along,Pi.smul_apply,smul_eq_mul,t.coord,hk]
  ring

end LineNormal
