module

public import Harbor.Projection

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
/-- Differentiate the planarity conditions, then subtract the interpolated
velocities and accelerations. Both new vectors lie on a single line. -/
theorem compatibility (e : Admits (X ⨯₃ Y) H K L X A B) (f : Admits (X ⨯₃ Y) H K L Y C F)
    (g : Admits (X ⨯₃ Y) H K L Z U W) (mov : (X ⨯₃ Y) ⨯₃ H≠0) :
    let R:= U-fit X Y Z A C
    R ⨯₃ (W-fit X Y Z B F-(3:ℝ) • fit X Y R A C)=0 := by
  have nz : X ⨯₃ Y≠0 := free_left mov
  have h := g.sub (e.fit_plane f g.1 nz)
  rw [sub_self] at h
  have a := h.2.2.1
  rw [dotProduct_zero,zero_add] at a
  exact rigid mov h (e.fit_plane f a nz)

/-- Non-normalized plane normal. -/
def normal (x y : ℝ→V ℝ) (t : ℝ) := (t⁻¹ • x t) ⨯₃ (t⁻¹ • y t)

def At (n : ℝ→V ℝ) (t : ℝ) (X Y Z : V ℝ) : Prop :=
  Admits (n t) (deriv n t) (deriv (deriv n) t) (deriv (deriv (deriv n)) t) X Y Z

lemma pairing (dx : HasDerivAt x X t) (dy : HasDerivAt y Y t) :
    HasDerivAt (fun s => x s ⬝ᵥ y s) (X ⬝ᵥ y t+x t ⬝ᵥ Y) t := by
  have k (i) := (hasDerivAt_pi.mp dx i).mul (hasDerivAt_pi.mp dy i)
  simp only [dotProduct,Fin.sum_univ_three]
  convert ((k 0).add (k 1)).add (k 2) using 1
  ring

lemma regular (a : ContDiffAt ℝ ∞ n t) : ContDiffAt ℝ ∞ (deriv n) t :=
  a.derivWithin (by simp)

lemma derivative (a : ContDiffAt ℝ ∞ n t) : HasDerivAt n (deriv n t) t :=
  (a.differentiableAt (by simp)).hasDerivAt

end Harbor
