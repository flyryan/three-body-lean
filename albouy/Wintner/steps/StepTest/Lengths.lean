module

public import StepTest.Rename

@[expose] public section
namespace StepTest
open Set Filter Topology Horizon Tilt Four Compass Survey EqualStep
open scoped Matrix
variable {m : Label→ℝ} {u : Row Label ℝ} {I : Set ℝ} {G : ℝ}
  {q v : ℝ→Row Label ℝ} {σ : Equiv.Perm Label} {x : Input}


def Matches (x : Input) (f : Label→Label) : Prop :=
  0<x.data (f 1) (f 0) ∧ ∀ i j : Label,
    x.data (f i) (f j)=((i.val:ℚ)-j.val)^2 * x.data (f 1) (f 0)

lemma matches_iff (f : Label→Label) (b : edge u=x.squares) :
    Matches x f ↔ 0<edge (u ∘ f) 1 0 ∧ ∀ i j,edge (u ∘ f) i j=
      (idx i-idx j)^2 * edge (u ∘ f) 1 0 := by
  have a (i j : Label) : edge (u ∘ f) i j=(x.data (f i) (f j):ℝ) := by
    change edge u (f i) (f j)=_
    rw [b]
    rfl
  simp only [a,idx,Matches]
  norm_cast

lemma square (x y : V ℝ) :
    (x-y) ⬝ᵥ (x-y) = x ⬝ᵥ x-2*(x ⬝ᵥ y)+y ⬝ᵥ y := by
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm y x]
  ring

lemma spacing : Spaced u ↔ ∀ i j,edge u i j=(idx i-idx j)^2 * edge u 1 0 := by
  constructor
  · intro h i j
    have d : u i-u j=(idx i-idx j) • (u 1-u 0) := by
      rw [sub_smul,←h i,←h j]
      abel
    rw [edge,d,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,edge]
    ring
  intro h i
  have a : idx 0=0:=by norm_num [idx]
  have b : idx 1=1:=by norm_num [idx]
  have p:=h i 0
  have q:=h i 1
  rw [a,sub_zero] at p
  rw [b] at q
  unfold edge at p q
  rw [show u i-u 1=(u i-u 0)-(u 1-u 0) from by abel,square] at q
  apply sub_eq_zero.mp
  apply Tilt.dot_eq_zero
  rw [square,smul_dotProduct,dotProduct_smul,dotProduct_smul]
  simp only [smul_eq_mul]
  linear_combination (1-idx i)*p+idx i*q

lemma detected (b : edge u=x.squares) (f : Label→Label) (h : Matches x f) :
    ∃ σ : Equiv.Perm Label, Spaced (u ∘ σ) := by
  obtain ⟨p,a⟩:=(matches_iff f b).mp h
  have r : Function.Injective f := by
    intro i j s
    have d:=a i j
    have c : edge (u ∘ f) i j=0:=edge_eq_zero.mpr (congrArg u s)
    rw [c] at d
    have e:=(mul_eq_zero.mp d.symm).resolve_right p.ne'
    have w:= sub_eq_zero.mp (sq_eq_zero_iff.mp e)
    apply Fin.ext
    unfold idx at w
    exact_mod_cast w
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp r), spacing.mpr a⟩

end StepTest
