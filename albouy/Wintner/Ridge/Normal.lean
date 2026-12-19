module

public import Ridge.Locate

@[expose] public section
noncomputable section
namespace Ridge
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle interaction
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c d : ℝ} {k : ℝ}

open Sail

lemma slice_flat (s : Separate m I q v u) (h : ∀ᶠ t in atTop,leanOn (q t)) (σ : Label→ι) :
    Flat (u ∘ σ) := by
  have k : Continuous (fun b : Row ι ℝ => (base (b ∘ σ)).det) := by
    simp only [Matrix.det_fin_three,base,Matrix.of_apply,Pi.sub_apply,Function.comp_apply]
    fun_prop
  have w := (k.tendsto u).comp s.limit
  exact flat_iff.mpr (tendsto_nhds_unique w (tendsto_const_nhds.congr' (by
    filter_upwards [h] with t l using (flat_iff.mp ((l.slice σ).scaled t⁻¹)).symm)))

omit [Fintype ι] in
lemma slice_cross {o i j l : ι} (a : Flat (u ∘ pick o i j l)) :
    (u l-u o) ⬝ᵥ ((u i-u o) ⨯₃ (u j-u o))=0 := by
  change tri (u l-u o) (u i-u o) (u j-u o)=0
  rw [cycle,tri,triple_product_eq_det]
  have e : Matrix.of ![u i-u o,u j-u o,u l-u o]=base (u ∘ pick o i j l) := by
    ext i;fin_cases i <;> rfl
  exact (congrArg Matrix.det e).trans (flat_iff.mp a)

lemma normal_exists (s : Separate m I q v u) (h : ∀ᶠ t in atTop,leanOn (q t))
    (w : breakUp m u) : leanOn u := by
  obtain ⟨σ,x,y,p⟩ := w
  obtain ⟨o,i,j,c⟩ := triangle p
  let z := (u i-u o) ⨯₃ (u j-u o)
  have b : z≠0 := by
    intro e
    have k : z ⬝ᵥ (x ⨯₃ y)=0 := by rw [e,zero_dotProduct]
    unfold z at k
    rw [cross_dot_cross] at k
    simp only [sub_dotProduct] at k
    apply c
    unfold area angle
    linear_combination k
  have same (l : ι) : u l ⬝ᵥ z=u o ⬝ᵥ z :=
    sub_eq_zero.mp ((sub_dotProduct _ _ _).symm.trans (slice_cross (slice_flat s h (pick o i j l))))
  exact ⟨z,b,fun i j=>by rw [sub_dotProduct,same i,same j,sub_self]⟩

end Ridge
