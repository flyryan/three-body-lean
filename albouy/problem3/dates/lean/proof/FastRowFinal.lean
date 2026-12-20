import FastRowPatch
import FastRowStrip

/-! Extraction of the first nonconstant observation term at the fast-pair boundary. -/
namespace Three.FastRow
noncomputable section
open Filter Topology Set PoleClock
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {O U : Set E} {J : Set ℝ} {M : Submodule ℝ (ℝ → ℝ)}
variable {f g : ℝ × E → ℝ → ℝ} {x : E} {t : ℝ}

/-- With any visible failure of proportionality, pick a common anchor and
    remove two powers of the inverse distance. The new leading rows are
    still in the same fixed finite span, and are not proportional at the
    selected point. Both rows extend to every limiting ellipse in O. -/
theorem anchor (h : Row O M f) (k : Row O M g) (e : Different J x f g)
    (o : IsOpen U) (q : U ⊆ O) (i : x ∈ U) :
    ∃ y ∈ U, ∃ a ∈ J, ∃ p r : ℕ, ∃ A B,
      Row O M A ∧ Row O M B ∧ B (0,y) a ≠ 0 ∧ A (0,y) a = 0 ∧
      (∃ u ∈ J, A (0,y) u ≠ 0) ∧
      ∀ᶠ z in 𝓝 ((0:ℝ),y), ∀ t ∈ J,
        f z t*g z a - g z t*f z a = z.1^p * A z t ∧
        g z t*g z a = z.1^r * B z t := by
  obtain ⟨V,d,b,⟨z,j⟩,e',a,m,n,w,l,w',p⟩ := patch h k e o q i
  have c := d.trans q
  obtain ⟨v,t,s⟩ := (e' z j).change (w'.active l j c m (p z j)) h k (c j)
  have aa : Row O M (wedge f g a) := h.anchored k a
  obtain ⟨r,A,u,v',y,y',t',h',k'⟩ := aa.extract b c t ⟨z,j,s⟩
  refine ⟨y,d y',a,m,r,n+n,A,_,u,l.scale (l.slice a),mul_ne_zero (p y y') (p y y'),
    v'.drop u y' c m (by intro z';simp [wedge,mul_comm]),⟨t',h',k'⟩,?_⟩
  filter_upwards [v' _ y', (w'.anchor (Subset.refl V) m) _ y'] with z p' q' t m'
  exact ⟨p' t m',q' t m'⟩

end
end Three.FastRow
