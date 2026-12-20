import SpanSpaceMirror

/-! The reflected state has the same energy, the same magnitude of angular momentum and all the same pairings. -/
namespace Three.SpanSpace
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}


def swap (n : V ℝ) (q : Triple) : Triple :=
  ⟨mirror n q.a,mirror n q.b,mirror n q.c⟩

def flip (n : V ℝ) (r : Snapshot) : Snapshot := (swap n r.1,swap n r.2)

lemma center (n : V ℝ) (a : m.Centered q) : m.Centered (swap n q) := by
  simp only [Centered,swap,←mirror_smul,←mirror_add]
  rw [show m.m₁ • q.a+m.m₂ • q.b+m.m₃ • q.c=0 from a,mirror_zero]

lemma valid (n : V ℝ) (a : m.Valid r) : m.Valid (flip n r) :=
  ⟨⟨(mirror_injective n).ne a.1.1,(mirror_injective n).ne a.1.2.1,
    (mirror_injective n).ne a.1.2.2⟩,center n a.2.1,center n a.2.2⟩

lemma energy (m : Data) (n : V ℝ) (q v : Triple) :
    m.energy (swap n q) (swap n v)=m.energy q v := by
  simp only [Data.energy,Data.kinetic,Data.potential,len,swap,←mirror_sub,mirror_dot]

lemma angularNorm (m : Data) (n : V ℝ) (q v : Triple) :
    m.angular (swap n q) (swap n v) ⋆₃ m.angular (swap n q) (swap n v)=
      m.angular q v ⋆₃ m.angular q v := by
  simp only [Data.angular,swap,add_dot,dot_add,mul_dot,dot_mul,Jacobi.lagrange,mirror_dot]

lemma level (n : V ℝ) (a : r∈m.shell h 0) : flip n r∈m.shell h 0 := by
  refine ⟨valid n a.1,(energy m n r.1 r.2).trans a.2.1,?_⟩
  by_contra g
  have j := (norm_positive g).ne'
  change m.angular (swap n r.1) (swap n r.2) ⋆₃ m.angular (swap n r.1) (swap n r.2)≠0 at j
  rw [angularNorm,a.2.2,zero_dot] at j
  exact j rfl

lemma vectors (n : V ℝ) (r : Snapshot) (i : Fin 4) :
    Shape.vectors (flip n r) i=mirror n (Shape.vectors r i) := by
  fin_cases i <;> simp [Shape.vectors,flip,swap,mirror_sub]

lemma gram (n : V ℝ) (r : Snapshot) : Shape.gram (flip n r)=Shape.gram r := by
  funext i
  rw [Shape.gram,vectors,vectors,mirror_dot,Shape.gram]

end
end Three.SpanSpace
