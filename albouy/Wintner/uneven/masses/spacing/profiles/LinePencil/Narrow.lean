module

public import LinePencil.Unpaired

@[expose] public section
noncomputable section
namespace LinePencil
open Four LineMoment
open scoped Matrix Classical

open Tilt Horizon Beam Strait Firth Set Filter Topology
variable {m : Label → ℝ} {q v : ℝ → Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {o : Label} {x y z : V ℝ} {α β γ μ : ℝ}
open LineCensus

/-- In the unpaired case, the third exceptional magnitude is confined to
one mass ray per oriented spacing pattern. The force weights include G. -/
theorem narrow (s : Separate m I q v u) (l : Gives m q u b)
    (f : ∀ᶠ t in atTop,leanOn (q t)) (np : ¬Plane I q)
    (a : Slope u b β) (un : ¬Paired m) :
    ∃ μ, CenteredLine m u μ ∧
    (β=0 ∨ 4*β^2=1 ∨ (4*β^2=3 ∧
      ∃ (o : Label) (x y z : V ℝ) (α β₀ γ : ℝ) (σ : Equiv.Perm Label) (U V p q₀ D t : ℝ),
        β₀^2=β^2 ∧ Alignment u b o x y z α β₀ γ ∧ StrictMono (axis u o x ∘ σ) ∧
        Choice (m ∘ σ) (axis u o x ∘ σ) (axis b o y ∘ σ) U V p q₀ D t)) := by
  have w : (fun i=> (1:ℝ)*m i)=m:=by funext i; exact one_mul _
  have ss : Separate (fun i=> (1:ℝ)*m i) I q v u := w.symm ▸ s
  have ll : Gives (fun i=> (1:ℝ)*m i) q u b := w.symm ▸ l
  have n : exceptional β := by
    by_contra j
    exact un (actual one_pos s.run.mass ss f np ll a j).1
  obtain ⟨o,x,y,z,α,γ,h⟩:=a
  have lin : Straight u := ⟨x,fun j=>by
    have k:=h.orthogonal.en;rw [j,zero_dotProduct] at k; exact zero_ne_one k,
    fun i j=>⟨_,h.line i j⟩⟩
  have he : ∃ μ, CenteredLine m u μ := by
    by_contra nx
    have ne : Beam.Independent (fun i=> (1:ℝ)*m i) u:=by rw [w];exact nx
    exact un (two_pairs s.away lin (Compass.required one_pos s.run.mass ss f np ne))
  obtain ⟨μ,e⟩:=he
  refine ⟨μ,e,?_⟩
  rcases n with n|n|n
  · exact .inl n
  · exact .inr (.inl n)
  right;right
  obtain ⟨x₀,z₀,β₀,σ,U,V,p,q₀,D,t,c,ax,r,g⟩:=
    obtain_choice s l f e h np un (by intro i;norm_num [i] at n) (by linarith)
  exact ⟨n,o,x₀,y,z₀,α,β₀,γ,σ,U,V,p,q₀,D,t,c,ax,r,g⟩

#print axioms narrow

end LinePencil
