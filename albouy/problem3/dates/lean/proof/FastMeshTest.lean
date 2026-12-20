import PoleFlatFinal

/-! Tests on sufficiently fine time grids for a compact family of continuous functions. -/
namespace Three.FastMesh
noncomputable section
open Filter Topology RealPhase Set
variable {E : Type} [NormedAddCommGroup E]
variable {a b d x : ℝ} {S : Set ℝ}


/-- Test times meeting every sufficiently long open interval. -/
def Hits (a b d : ℝ) (S : Set ℝ) :=
  ∀ l r : ℝ, a < l → r < b → d < r-l → ∃ t ∈ S, t ∈ Ioo l r

lemma Hits.thicker {e : ℝ} (u : Hits a b d S) (y : d ≤ e) :
    Hits a b e S :=
  fun l r p q h => u l r p q (y.trans_lt h)

/-- A continuous family with no identically zero member over a compact
parameter set can be tested by any sufficiently fine set of readings. -/
theorem test {K : Set E} (k : IsCompact K) {f : E → ℝ → ℝ}
    (h : ∀ x ∈ K, ∃ t ∈ Ioo a b,
      f x t ≠ 0 ∧ ContinuousAt (fun v : E × ℝ => f v.1 v.2) (x,t)) :
    ∃ d : ℝ, 0 < d ∧ ∀ S, Hits a b d S → ∀ x ∈ K, ∃ t ∈ S, f x t ≠ 0 := by
  apply k.induction_on (p:=fun M => ∃ d : ℝ, 0 < d ∧
    ∀ S, Hits a b d S → ∀ x ∈ M, ∃ t ∈ S, f x t ≠ 0)
  · exact ⟨1,one_pos,by simp⟩
  · rintro U V k ⟨d,p,j⟩
    exact ⟨d,p,fun S b v m => j S b _ (k m)⟩
  · rintro U V ⟨c,p,t⟩ ⟨d,q,u⟩
    refine ⟨min c d,lt_min p q,?_⟩
    rintro S e x (i|i)
    · exact t _ (e.thicker (min_le_left _ _)) _ i
    · exact u _ (e.thicker (min_le_right _ _)) _ i
  intro x w
  obtain ⟨t,i,r,c⟩ := h x w
  obtain ⟨U,u,V,v,e⟩ := mem_nhds_prod_iff.mp (c.eventually_ne r)
  obtain ⟨l,m,g,y⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem v (isOpen_Ioo.mem_nhds i))
  have a' : a < (l+t)/2 := (y (show (l+t)/2 ∈ Ioo l m from
      ⟨by linarith [g.1], by linarith [g.1,g.2]⟩)).2.1
  have b' : (t+m)/2 < b := (y (show (t+m)/2 ∈ Ioo l m from
      ⟨by linarith [g.1,g.2], by linarith [g.2]⟩)).2.2
  refine ⟨U,mem_nhdsWithin_of_mem_nhds u,(m-l)/4,by linarith [g.1,g.2],?_⟩
  intro S s z j
  obtain ⟨q,r,o,f⟩ := s _ _ a' b' (by linarith [g.1,g.2])
  exact ⟨q,r,e (a:=(z,q)) ⟨j,(y ⟨by linarith [g.1],by linarith [g.2]⟩).1⟩⟩

end
end Three.FastMesh
