import CurveTwoValues

/-! The second edge can be prescribed exactly in any allowed plane, at any energy. -/
namespace Three.Curve
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Incidence MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}
  {Q : Ideal CartesianRing} {d : ℕ} {W : Set (V ℝ)}


lemma apart (b : (q.b-q.a) ×₃ (q.c-q.b)≠0) : q.apart := by
  refine ⟨fun v => b ?_,fun v => b ?_,fun v => b ?_⟩
  · rw [v,sub_self]
    simp [cross]
  · rw [v,sub_self]
    simp [cross]
  rw [v,←neg_sub q.b q.c,←neg_one_smul ℝ (q.b-q.c),cross_scaled,cross_self,smul_zero]

theorem prescribe (m : Data) (h : ℝ) (z : n≠0) (k : e≠0) (b : e ⋆₃ n=0) :
    ∃ r∈flat m h n, area r≠0 ∧ r.1.c-r.1.b=e := by
  obtain ⟨u,g⟩ := recover k b
  have d : u≠0 := by
    intro c
    exact z (by rw [←g,c];simp [cross])
  obtain ⟨s,j,l⟩ := SpanSpace.small m h d
  let q := m.body (pack (s • u) e)
  have x : q.b-q.a=s • u := congrArg Ruler.x (m.body_pair (pack (s • u) e))
  have y : q.c-q.b=e := congrArg Ruler.y (m.body_pair (pack (s • u) e))
  have a : (q.b-q.a) ×₃ (q.c-q.b)≠0 := by
    rw [x,y,scaled_cross,g]
    exact smul_ne_zero j.ne' z
  have v : (q.b-q.a) ⋆₃ n=0 := by rw [x,mul_dot,←g,dot_comm,cross_dot_l,mul_zero]
  obtain ⟨p,r,t,i⟩ := SpanSpace.radial (apart a) (m.body_centered _)
    (SpanSpace.room (h:=h) (by rw [x];exact l))
  have vx : p.b-p.a=t • (q.b-q.a) := congrArg Ruler.x i
  have vy : p.c-p.b=t • (q.c-q.b) := congrArg Ruler.y i
  refine ⟨(q,p),⟨r,v,y.symm ▸ b,?_,?_⟩,a,y⟩
  · rw [vx,mul_dot,v,mul_zero]
  rw [vy,mul_dot,y,b,mul_zero]

end
end Three.Curve
