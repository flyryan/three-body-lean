import SphereMap

/-! Every angular-kernel velocity at a triangle comes from a horizontal linear change of its edges. -/
namespace Three.Sphere
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}


def Fits (m : Data) (q u : Point) :=
  ∃ a b c d : ℝ, skew m (RingHom.id ℝ) a b c d=0 ∧ u=mix q a b c d

lemma absoluteSpin (m : Data) {q : Triple} (z : m.Centered q) (u : Triple) :
    spin m (RingHom.id ℝ) q.pair u.pair=m.mass • m.angular q u := by
  change wedge m q.pair u.pair=_
  unfold Centered at z
  rw [Axial.absolute,z,zero_cross,sub_zero]

lemma levelSpin (a : r∈m.shell h ℓ) :
    spin m (RingHom.id ℝ) r.1.pair r.2.pair=m.mass • ℓ := by
  rw [absoluteSpin m a.1.2.1,a.2.2]

lemma combo {u v w : V ℝ} (b : u ×₃ v≠0) (d : w ⋆₃ (u ×₃ v)=0) :
    ∃ i j : ℝ, w=i • u+j • v := by
  obtain ⟨i,j,l⟩ := Jacobi.span ((dot_comm _ _).trans d) b
  exact ⟨i,j,by rw [sub_eq_zero.mp l |> sub_eq_iff_eq_add.mp,add_comm]⟩

lemma triangle (z : m.Centered q) (l : q.apart)
    (b : Ruler.x q.pair ×₃ Ruler.y q.pair≠0) (a : spin m (RingHom.id ℝ) q.pair x=0) :
    Fits m q.pair x := by
  have s : (q,m.body x)∈m.shell (m.energy q (m.body x)) 0 := by
    refine ⟨⟨l,z,m.body_centered _⟩,rfl,?_⟩
    apply smul_right_injective (V ℝ) m.mass_pos.ne'
    dsimp only
    rw [smul_zero,←absoluteSpin m z,m.body_pair]
    exact a
  obtain ⟨_,_,d,e⟩ := spontaneous s
  obtain ⟨a₁,a₂,f⟩ := combo b d
  obtain ⟨a₃,a₄,g⟩ := combo b e
  have i : x=mix q.pair a₁ a₂ a₃ a₄ := by
    rw [←m.body_pair x]
    exact congrArg₂ pack f g
  rw [i,momentum] at a
  exact ⟨a₁,a₂,a₃,a₄,(smul_eq_zero.mp a).resolve_right b,i⟩

end
end Three.Sphere
