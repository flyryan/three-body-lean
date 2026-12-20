import FastRowDiff
import FastRowExtract

/-! Locate an active denominator on the region with a surviving observation difference. -/
namespace Three.FastRow
noncomputable section
open Filter Topology Set PoleClock
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {O U : Set E} {J : Set ℝ} {M : Submodule ℝ (ℝ → ℝ)}
variable {f g : ℝ × E → ℝ → ℝ} {x : E} {t : ℝ}

/-- Keep all denominator rows on one common analytic domain. The powers
    are canceled on an open set with a nonvanishing difference witness. -/
theorem patch (h : Row O M f) (k : Row O M g) (e : Different J x f g)
    (o : IsOpen U) (q : U ⊆ O) (i : x ∈ U) :
    ∃ V : Set E, V ⊆ U ∧ IsOpen V ∧ V.Nonempty ∧
      (∀ y ∈ V, Different J y f g) ∧
      ∃ a ∈ J, ∃ n : ℕ, ∃ w, Row O M w ∧ Stripped V J n g w ∧
        ∀ y ∈ V, w (0,y) a ≠ 0 := by
  obtain ⟨R,r,p,t⟩ := mem_nhds_iff.mp ((o.eventually_mem i).and (e.more h k (q i)))
  have ru : R ⊆ U := fun _ j => (r j).1
  obtain ⟨z,b,d⟩ := e.second
  obtain ⟨n,w,aw,sw,y,j,a,m,l⟩ := k.extract p (ru.trans q) b ⟨x,t,d⟩
  have ne := ((aw.slice a).front y (q (ru j))).continuousAt.eventually_ne l
  obtain ⟨V,u,s,v⟩ := mem_nhds_iff.mp ((p.eventually_mem j).and ne)
  have vr : V ⊆ R := fun _ b' => (u b').1
  exact ⟨V,vr.trans ru,s,⟨y,v⟩,fun _ j' => (r (vr j')).2,a,m,n,w,aw,
    fun y' i' => sw y' (vr i'),fun _ i' => (u i').2⟩

end
end Three.FastRow
