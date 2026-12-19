module

public import Horizon.Turn

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Four Tilt Finset
open scoped Matrix
variable {m : Label → ℝ} {u : Row Label ℝ} {x y z : V ℝ} {A : Kernel ℝ}
  {k : ℝ} {i j l o : Label} {g : Profile}

def spine (k : ℝ) (g : Profile) := -g.1-k
def width (k : ℝ) (g : Profile) := g.2+2*k*g.1+k^2

structure Marks (m : Label → ℝ) (u : Row Label ℝ) (x y z : V ℝ) (k : ℝ) : Prop where
  mass : ∀ i,0<m i
  apart : Apart u
  basis : tri x y z≠0
  ortho : overlap m y z=0
  groups : ∀ g∈catalog m u, mixed g → ∃ c : ℝ, act (groupK m u g) y=c • y
  length : ∀ i j,len (u j-u i)^2 = jump x i j^2+jump y i j^2
  first : ∀ i j, spine k (chart m u i j)*len (u j-u i)^2 = jump x i j*jump z i j
  second : ∀ i j, width k (chart m u i j)*len (u j-u i)^2 = jump z i j^2

lemma polar {n : V ℝ} (h : Ortho y x n) (v w : V ℝ) (e : v ⬝ᵥ n=0) :
    v ⬝ᵥ w=(v ⬝ᵥ x)*(w ⬝ᵥ x)+(v ⬝ᵥ y)*(w ⬝ᵥ y) := by
  conv_lhs => rw [h.resolve v]
  rw [e,zero_smul,add_zero,add_dotProduct,smul_dotProduct,smul_dotProduct,
    dotProduct_comm y w,dotProduct_comm x w,add_comm]
  rfl

lemma jump_sub (x z : V ℝ) (k : ℝ) (i j : Label) :
    jump (x-k • z) i j=jump x i j-k*jump z i j := by
  rw [←beam_gap (fun _=>1),←beam_gap (fun _=>1) x,←beam_gap (fun _=>1) z,
    beam_sub,beam_sub,beam_mul,beam_mul]
  ring

lemma terms_at (v f : V ℝ) {n : V ℝ} (h : Ortho y x n) (e : v ⬝ᵥ n=0)
    (d : f ⬝ᵥ n=0) (w : v=0 → f=0) (c : f ⬝ᵥ y=k*(v ⬝ᵥ y)) :
    spine k (profile v f)*len v^2=(v ⬝ᵥ x)*(f ⬝ᵥ x-k*(v ⬝ᵥ x)) ∧
    width k (profile v f)*len v^2=(f ⬝ᵥ x-k*(v ⬝ᵥ x))^2 := by
  by_cases a : v=0
  · rw [w a,a];simp [len_sq]
  have n0 := (dot_pos a).ne'
  simp only [spine,width,profile,len_sq]
  rw [neg_div,neg_neg]
  constructor
  · rw [sub_mul,div_mul_cancel₀ _ n0,polar h f v d,polar h v v e,c];ring
  rw [add_mul,add_mul,div_mul_cancel₀ _ n0,mul_assoc,neg_mul,div_mul_cancel₀ _ n0,
    polar h f v d,polar h v v e,polar h f f d,c]
  ring

end Horizon
