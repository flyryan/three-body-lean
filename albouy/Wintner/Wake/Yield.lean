module

public import Wake.Affine

@[expose] public section
noncomputable section
namespace Wake
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding grav pivot_dot lever_dot angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
open Sail
local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {g : Profile} {n : V ℝ}
open Shadow
open Ridge
variable {L : Grid ι} {k a : ℝ} {h : Profile} {W : Row ι ℝ} {Z : ι→ℝ}


/-- In a diagonal exceptional velocity diagram, the normal offset is an
eigenvector for every mixed class separately, modulo translations. -/
def Parallel (m : ι → ℝ) (u : Row ι ℝ) (q : ℝ → Row ι ℝ) :=
  ∃ (x y z : V ℝ) (a k : ℝ), z≠0 ∧ (∀ i j,(u i-u j) ⬝ᵥ z=0) ∧ coordinates x y z ∧
    x ⬝ᵥ x=1 ∧ y ⬝ᵥ y=1 ∧ x ⬝ᵥ y=0 ∧ x ⬝ᵥ z=0 ∧ y ⬝ᵥ z=0 ∧
    (∀ i j,Tendsto (fun t=>(q t i-q t j) ⬝ᵥ z) atTop (𝓝 (angle u y i-angle u y j))) ∧
    Comb (angle u x) (angle u y) (angle (force m u) x) a 0 ∧
    Comb (angle u x) (angle u y) (angle (force m u) y) 0 k ∧
    ∀ g∈bins m u, mixed g → Linear (angle u y) (rows m u g (angle u y))


lemma separate_rates (c : coordinates x y z) (e : ∀ i j,(u i-u j) ⬝ᵥ z=0)
    (f : Comb (angle u x) (angle u y) (angle (force m u) x) a 0)
    (p : Comb (angle u x) (angle u y) (angle (force m u) y) 0 k)
    (d : Apart u) (j₀ : g∈bins m u) (t : mixed g) : a≠k := by
  rintro rfl
  obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp j₀
  change mixed (tag m u i j) at t
  have l : j≠i := by rintro rfl;simp [mixed,tag,profile] at t
  have v := dot_pos (sub_ne_zero.mpr (d j i l))
  have b (i) : force m u i ⬝ᵥ z=0 := by
    simp only [force,sum_dotProduct,smul_dotProduct,e,smul_zero,Finset.sum_const_zero]
  have r : force m u j-force m u i=a • (u j-u i) := by
    have d := c (force m u j-force m u i) (by rw [sub_dotProduct,b,b,sub_zero])
    have h := c (u j-u i) (e j i)
    have u := f j i
    have t := p j i
    simp only [angle,zero_mul,zero_add,add_zero,sub_dotProduct] at d h u t
    rw [d,u,t]
    rw [h,smul_add,smul_smul,smul_smul]
  simp only [mixed,tag,profile,r,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    neg_div,mul_div_cancel_right₀ _ v.ne',←mul_assoc,neg_sq] at t
  exact (lt_irrefl _) (show a*a<a*a by simpa only [sq] using t)

theorem principal (s : Separate m I q v u)
    (e : ∀ᶠ t in atTop,leanOn (q t)) (r : ¬Straight u) (o : ι)
    (t : Oar.Principal m u q) : Chords.LocalAffine I q ∨ Parallel m u q := by
  obtain ⟨x,y,z,a,k,n,c,d,u₀,u₁,b₁,b₂,b₃,l,f,h⟩ := t
  by_cases w : ∀ g∈bins m u,mixed g → Linear (angle u y) (rows m u g (angle u y))
  · exact .inr ⟨x,y,z,a,k,n,c,d,u₀,u₁,b₁,b₂,b₃,l,f,h,w⟩
  push Not at w
  obtain ⟨g,j,w,v₀⟩ := w
  obtain ⟨b,hb⟩ := s.constant
  have t : aligned u b y z := fun i j => tendsto_nhds_unique (limiting hb c i j) (l i j)
  obtain ⟨i,k₁,t₁⟩ := Sail.pivot r d c o
  obtain ⟨f₁,f₂⟩ := Beam.own t₁
  have a₀ := separate_rates d c f h s.away j w
  have A : Deck m u b (Beam.frame t₁) x y z k a :=
    ⟨s.run.mass,s.away,d,c,f₁,f₂,t₁,f,h,t,u₀,b₁,b₂,n,a₀⟩
  exact .inl (A.affine s hb e j w v₀)

end Wake
