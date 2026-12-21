module

public import LinePencil.Orient

@[expose] public section
noncomputable section
namespace LinePencil
open Four LineMoment
open scoped Matrix Classical

open Tilt Horizon Beam Strait Firth Set Filter Topology
variable {m : Label → ℝ} {q v : ℝ → Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {o : Label} {x y z : V ℝ} {α β γ μ : ℝ}
open LineCensus EqualStep

lemma pairs (σ : Equiv.Perm Label) (p : PairedOrder (m ∘ σ)) : Paired m := by
  let f := fun i=>σ (EqualStep.flip (σ.symm i))
  have g : ∀ i,EqualStep.flip (EqualStep.flip i)=i := by decide
  have h : ∀ i,EqualStep.flip i≠i := by decide
  have l : ∀ i,f i≠i:=by
    intro i e
    exact h (σ.symm i) (σ.injective (e.trans (σ.apply_symm_apply i).symm))
  have inv : Function.Involutive f := by
    intro i
    simp only [f,Equiv.symm_apply_apply,g,Equiv.apply_symm_apply]
  have prop : ∀ i,m i=m (f i):=by
    intro i
    have q:=pair_iff.mpr (show (m ∘ σ) 0=(m ∘ σ) 3 ∧ (m ∘ σ) 1=(m ∘ σ) 2 from p) (σ.symm i)
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using q.symm
  have d:=(Compass.nine_iff f).mpr ⟨inv,0,l 0⟩
  simp only [Compass.nine,List.mem_cons,List.not_mem_nil,or_false] at d
  rcases d with g|g|g|g|g|g|g|g|g <;> rw [g] at l prop
  · exact (l 2 rfl).elim
  · exact (l 1 rfl).elim
  · exact (l 1 rfl).elim
  · exact (l 0 rfl).elim
  · exact (l 0 rfl).elim
  · exact (l 0 rfl).elim
  · exact .inl ⟨prop 0,prop 2⟩
  · exact .inr (.inl ⟨prop 0,prop 1⟩)
  exact .inr (.inr ⟨prop 0,prop 1⟩)

/-- Either of the two nonzero shears of squared size 3/4 gives this same
ordered one-parameter mass ray after choosing the two spacing ratios. -/
theorem obtain_choice (s : Separate m I q v u) (l : Gives m q u b)
    (f : ∀ᶠ t in atTop,leanOn (q t)) (e : CenteredLine m u μ)
    (a : Alignment u b o x y z α β γ) (np : ¬Plane I q) (un : ¬Paired m)
    (r : β≠0) (r' : 4*β^2≠1) :
    ∃ (x₀ z₀ : V ℝ) (β₀ : ℝ) (σ : Equiv.Perm Label) (U V p q₀ D t : ℝ), β₀^2=β^2 ∧
      Alignment u b o x₀ y z₀ α β₀ γ ∧ StrictMono (axis u o x₀ ∘ σ) ∧
      Choice (m ∘ σ) (axis u o x₀ ∘ σ) (axis b o y ∘ σ) U V p q₀ D t := by
  obtain ⟨x₀,z₀,β₀,σ,orientation,a',sorted,d⟩:=order a s.away
  have k : β₀^2=β^2 := by rcases orientation with rfl|rfl <;> ring
  have t : Regular 3 β₀:=by
    apply small_regular
    · intro hz
      rw [hz,zero_pow (by decide)] at k
      exact pow_ne_zero 2 r k.symm
    rwa [k]
  rcases direction s l f e a' np t σ sorted d with ⟨_,_,p⟩|⟨U,V,p₀,q₀,D,t₀,k₀⟩
  · exact (un (pairs σ p)).elim
  exact ⟨x₀,z₀,β₀,σ,U,V,p₀,q₀,D,t₀,k,a',sorted,k₀⟩
#print axioms obtain_choice

end LinePencil
