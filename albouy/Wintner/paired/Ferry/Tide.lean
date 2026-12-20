module

public import Ferry.Compass

@[expose] public section
noncomputable section
namespace Ferry
open Set Filter Topology Four Tilt Harbor
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
def tidal (a : ℝ) (D Z : V ℝ) :=
  (3*a*(D ⬝ᵥ Z)/len D^5) • D - (a/len D^3) • Z

lemma tide_one (p : X-Y≠0) (Z : V ℝ) (a:ℝ) :
    HasDerivAt (fun t:ℝ=> (a*(len (X-(Y+t • Z)))⁻¹^3) • (X-(Y+t • Z)))
      (tidal a (X-Y) Z) 0 := by
  have k : HasDerivAt (fun t:ℝ=>X-(Y+t • Z)) (-Z) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const Z).const_add Y).const_sub X
  have n : 0<radius (fun t:ℝ=>X-(Y+t • Z)) 0 := by simpa [radius] using len_pos p
  have h := (((radial_at (w:=fun _=>-Z) k n).inv n.ne').pow 3).const_mul a
  convert h.smul k using 1
  · rfl
  simp only [Pi.pow_apply,Pi.inv_apply,tidal,radial,radius,zero_smul,add_zero,dotProduct_neg,smul_neg,sub_eq_add_neg]
  rw [add_comm]
  congr 1
  all_goals
    congr 2
    field_simp
  ring

variable [Fintype ι]

def tide (m : ι→ℝ) (u : Row ι ℝ) (i : ι) (Z : V ℝ) :=
  ∑ k∈(cluster u i)ᶜ, tidal (m k) (u k-u i) Z

theorem field_eq (m : ι→ℝ) (u : Row ι ℝ) (i : ι) (Z : V ℝ) :
    field m u i Z=tide m u i Z := by
  let curve : ℝ → Row ι ℝ × V ℝ := fun t=>(u,u i+t • Z)
  have k : HasDerivAt curve (0,Z) 0 := by
    simpa only [one_smul] using (hasDerivAt_const (0:ℝ) u).prodMk
      (((hasDerivAt_id' (0:ℝ)).smul_const Z).const_add (u i))
  have e : HasFDerivAt (beyond m u i) (fderiv ℝ (beyond m u i) (u,u i)) (curve 0) := by
    simp only [curve,zero_smul,add_zero]
    exact ((beyond_smooth m u i).differentiableAt one_ne_zero).hasFDerivAt
  apply (e.comp_hasDerivAt 0 k).unique
  unfold tide
  exact HasDerivAt.fun_sum (fun j s=>tide_one
    (sub_ne_zero.mpr fun eq=>Finset.mem_compl.mp s (inside.mpr eq)) Z (m j))

end Ferry
