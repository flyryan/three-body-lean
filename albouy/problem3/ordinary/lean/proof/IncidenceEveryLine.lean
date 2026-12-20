import IncidenceClosed

/-! Straight radial motions on every prescribed line occur whenever the normal equation vanishes at zero. -/
namespace Three.Incidence
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}


lemma along {u : Triple} {s t : ℝ} (x : q.b-q.a=s • n) (y : q.c-q.b=n)
    (g : u.pair=t • q.pair) : axial (q,u) := by
  have a : u.b-u.a=t • (q.b-q.a) := congrArg Ruler.x g
  have b : u.c-u.b=t • (q.c-q.b) := congrArg Ruler.y g
  have d (i : Fin 4) : ∃ c : ℝ, Shape.vectors (q,u) i=c • n := by
    fin_cases i
    · exact ⟨s,x⟩
    · exact ⟨1,by rw [one_smul];exact y⟩
    · exact ⟨t*s,by rw [mul_smul,←x];exact a⟩
    exact ⟨t,by rw [←y];exact b⟩
  intro i
  obtain ⟨v,k⟩ := d i
  obtain ⟨w,l⟩ := d 0
  rw [probe,k,l,scaled_cross,cross_scaled,cross_self,smul_zero,smul_zero]

theorem every_line (m : Data) (h : ℝ) (f : eval 0 F=0) (z : n≠0) :
    ∃ r∈locus m h F, axial r ∧ r.1.c-r.1.b=n := by
  obtain ⟨q,s,c,a,x,y,b⟩ := m.deep_pair z (-h)
  obtain ⟨u,v,t,g⟩ := SpanSpace.radial (h:=h) a c (by linarith)
  have j := along x y g
  exact ⟨(q,u),⟨v,fun i => by rw [j i];exact f⟩,j,y⟩

lemma not_plane (w : (locus m h F).Nonempty) : ¬onePlane (locus m h F) := by
  rintro ⟨n,i,a⟩
  obtain ⟨t,v⟩ := w
  have f := v.2 0
  rw [probe,cross_self] at f
  obtain ⟨r,j,_,e⟩ := every_line m h f i
  have k := (a r j).2.1
  rw [e] at k
  exact (norm_positive i).ne' k

end
end Three.Incidence
