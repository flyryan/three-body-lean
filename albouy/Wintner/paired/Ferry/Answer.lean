module

public import Ferry.Tide

@[expose] public section
noncomputable section
namespace Ferry
open Set Filter Topology Four Tilt Harbor
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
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


/-- The direction, velocity, torque and first bending correction of an isolated
escaping pair in a genuinely changing plane. All accelerations in the conclusion
are computed on the limiting configuration, with the original mass weights. -/
theorem moving_plane (rotates : ¬Plane I q) :
    ∃ Z, Compass (G*(m i + m j)) (Harbor.edge q i j) (Harbor.edge v i j)
      Z (tide (fun a=>G*m a) u i Z) ∧ Compatible (fun a=>G*m a) u Z := by
  have p : Exterior (fun a=>G*m a) I q v u :=
    ⟨Four.newton hG hm op conn apart dq dv,late,limit⟩
  obtain ⟨Z,w,l⟩:=pair_result (i:=i) (j:=j) ⟨different,same,only_two⟩ p planar rotates tri
  refine ⟨Z,?_,l⟩
  rw [mul_add,←field_eq]
  exact w

end Ferry
