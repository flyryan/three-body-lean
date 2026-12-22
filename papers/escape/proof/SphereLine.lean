import SphereTriangle

/-! At a lineup a correction vanishing on that line makes any longitudinal replacement horizontal on all triangles. -/
namespace Three.Sphere
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}


lemma zeroSkew (m : Data) (a b t : ℝ) :
    ∃ l : ℝ, skew m (RingHom.id ℝ) (a-t*l) l (b-t^2*l) (t*l)=0 := by
  let l := (m.m₂*m.m₃*b+m.m₁*m.m₃*(a+b))/Ruler.weight m t
  have e : Ruler.weight m t*l=m.m₂*m.m₃*b+m.m₁*m.m₃*(a+b) :=
    mul_div_cancel₀ _ (Ruler.weight_pos m t).ne'
  refine ⟨l,?_⟩
  rw [Ruler.weight] at e
  simp only [skew,RingHom.id_apply]
  linear_combination e

lemma line (m : Data) (n : Ruler.x x≠0) (l : Ruler.x x ×₃ Ruler.y x=0)
    (p : Ruler.x x ×₃ Ruler.x y=0) (d : Ruler.x x ×₃ Ruler.y y=0) :
    Fits m x y := by
  obtain ⟨t,z⟩ := tilt_real n l
  obtain ⟨a,g⟩ := tilt_real n p
  obtain ⟨b,k⟩ := tilt_real n d
  obtain ⟨v,s⟩ := zeroSkew m a b t
  refine ⟨_,_,_,_,s,?_⟩
  funext i
  rcases i with i|i
  · change Ruler.x y i=(((a-t*v) • Ruler.x x+v • Ruler.y x) i)
    rw [g,z,smul_smul,←add_smul,show a-t*v+v*t=a by ring]
  change Ruler.y y i=(((b-t^2*v) • Ruler.x x+(t*v) • Ruler.y x) i)
  rw [k,z,smul_smul,←add_smul,show b-t^2*v+t*v*t=b by ring]

end
end Three.Sphere
