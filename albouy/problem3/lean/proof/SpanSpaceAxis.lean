import SpanSpaceSmall

/-! Every ordering of sufficiently short collinear states can be realized inside an allowed span. -/
namespace Three.SpanSpace
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}


lemma on_axis (a : saturated m h 0 S) (k : r∈S)
    (l : ∀ n, Frame.inPlane n r → n ⋆₃ x₀=0) (j : -h<m.G*m.m₁*m.m₂/len x₀)
    (z : x₀≠0) {b : ℝ} (y : b≠0) (d : b+1≠0) :
    ∃ t∈S, t.1.pair=pack x₀ (b • x₀) := by
  let q := m.body (pack x₀ (b • x₀))
  have f : q.pair=pack x₀ (b • x₀) := m.body_pair _
  have u : q.b-q.a=x₀ := congrArg Ruler.x f
  have v : q.c-q.b=b • x₀ := congrArg Ruler.y f
  have e : q.c-q.a=(b+1) • x₀ := by rw [add_smul,one_smul,←v,←u]; abel
  have o : q.apart := by
    refine ⟨(sub_ne_zero.mp ?_).symm,(sub_ne_zero.mp ?_).symm,(sub_ne_zero.mp ?_).symm⟩
    · exact u.trans_ne z
    · exact v.trans_ne (smul_ne_zero y z)
    exact e.trans_ne (smul_ne_zero d z)
  obtain ⟨w,g,c,p⟩ := radial o (m.body_centered _) (room (by rw [u];exact j))
  refine ⟨(q,w),a r k _ g ?_,f⟩
  intro n h
  apply Sphere.inPlane.mpr
  change Flat n q.pair ∧ Flat n w.pair
  rw [p,f]
  change (n ⋆₃ x₀=0 ∧ n ⋆₃ (b • x₀)=0) ∧
    (n ⋆₃ (c • x₀)=0 ∧ n ⋆₃ (c • b • x₀)=0)
  simp only [dot_mul,l n h,mul_zero,and_self]

end
end Three.SpanSpace
