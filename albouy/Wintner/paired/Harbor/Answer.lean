module

public import Harbor.Arrival
public import Four.Equations

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable [Fintype ι] [DecidableEq ι] {G : ℝ}
    (hG : 0<G) (hm : ∀ i, 0<m i)
    (op : IsOpen I) (conn : IsPreconnected I) (apart : ∀ t ∈ I, Four.Apart (q t))
    (dq : ∀ t ∈ I, HasDerivAt q (v t) t)
    (dv : ∀ t ∈ I, ∀ i, HasDerivAt (fun u => v u i)
      (∑ j ∈ Finset.univ.erase i, ((G*m j) / (√((q t j-q t i) ⬝ᵥ (q t j-q t i)))^3)
        • (q t j - q t i)) t)
    (late : ∀ᶠ t in atTop,t∈I)
    (limit : Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 u))
    (different : i≠j) (same : u j=u i) (only_two : ∀ k, u k=u i → k=i ∨ k=j)
    (tri : ∃ o l k, (u l-u o) ⨯₃ (u k-u o)≠0)
    (planar : ∀ᶠ t in atTop, flat (q t))
include hG hm op conn apart dq dv late limit different same only_two tri planar

/-- The only possible escape scale for an isolated pair in a changing plane
when the limiting velocity diagram has affine rank at least two. -/
theorem moving_plane (rotates : ¬Plane I q) :
    Parabolic (G*(m i + m j)) (edge q i j) (edge v i j) := by
  have p : Exterior (fun i=>G*m i) I q v u :=
    ⟨Four.newton hG hm op conn apart dq dv,late,limit⟩
  rw [mul_add]
  exact p.outcome (i:=i) (j:=j) ⟨different,same,only_two⟩ tri planar rotates

/-- Arbitrarily late returns to a bounded relative distance force one fixed plane
on the full ordinary interval, even when another cluster is singular in the limit. -/
theorem returning (B : ℝ) (visits : ∃ᶠ t in atTop,len (q t j-q t i) ≤ B) :
    ∃ n : V ℝ, n ≠ 0 ∧ ∀ t∈I, ∀ a b, (q t a-q t b) ⬝ᵥ n = 0 := by
  by_contra np
  have p := moving_plane hG hm op conn apart dq dv late limit different same only_two tri planar np
  obtain ⟨_,a,b⟩ := (visits.and_eventually (p.escapes.eventually (eventually_gt_atTop B))).exists
  exact (not_lt_of_ge a) b

end Harbor
