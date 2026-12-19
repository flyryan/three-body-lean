import SpanSpaceAxis

/-! A saturated prime family at zero angular momentum must have a noncollinear state. -/
namespace Three.SpanSpace
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}


lemma slope {σ : Edge → ℝ} {b : ℝ} (v : m.Valid r) (o : Collinear.Order σ r.1.pair)
    (j : r.1.pair=pack x₀ (b • x₀)) (z : x₀≠0) :
    σ .y=b*RealPhase.dist r.1.pair .x*(RealPhase.dist r.1.pair .y)⁻¹ := by
  have p := (Place.positive v .x).ne'
  have g := o .y
  have x : B .x r.1.pair=x₀ := congrArg Ruler.x j
  have y : B .y r.1.pair=b • x₀ := congrArg Ruler.y j
  rw [bearing,bearing,normed,normed,x,y,smul_smul,smul_smul] at g
  have e := smul_left_injective ℝ z g
  calc
    _ = (σ .y*(RealPhase.dist r.1.pair .x)⁻¹)*RealPhase.dist r.1.pair .x := by
      rw [mul_assoc,inv_mul_cancel₀ p,mul_one]
    _ = _ := by rw [←e]; ring

theorem triangle (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (a : saturated m h 0 S) : ∃ r∈S, area r≠0 := by
  by_contra! d
  obtain ⟨U,k,_⟩ := Jacobi.generic (W:=relative '' S) ((same_prime s).mp p)
  have w : Ruler.At m h 0 S (germAt U) := ⟨s,k⟩
  obtain ⟨σ,_,f⟩ := Collinear.actual w d
  obtain ⟨r,i⟩ := has_snapshot ((same_prime s).mp p)
  have x := sub_ne_zero.mpr (s i).1.1.1.symm
  obtain ⟨t,b,j⟩ := small m h x
  have u (n) (l : Frame.inPlane n r) : n ⋆₃ (t • (r.1.b-r.1.a))=0 := by
    rw [dot_mul,dot_comm,l.1,mul_zero]
  have z := smul_ne_zero b.ne' x
  obtain ⟨r₁,i₁,g₁⟩ := on_axis (b:=1) a i u j z one_ne_zero (by norm_num)
  obtain ⟨r₂,i₂,g₂⟩ := on_axis (b:=-2) a i u j z (by norm_num) (by norm_num)
  have l : 0<σ .y := by
    rw [slope (s i₁).1 (f _ i₁) g₁ z]
    exact mul_pos (mul_pos zero_lt_one (Place.positive (s i₁).1 .x))
      (inv_pos.mpr (Place.positive (s i₁).1 .y))
  have g : σ .y<0 := by
    rw [slope (s i₂).1 (f _ i₂) g₂ z]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (Place.positive (s i₂).1 .x))
      (inv_pos.mpr (Place.positive (s i₂).1 .y))
  exact (lt_asymm l g)

end
end Three.SpanSpace
