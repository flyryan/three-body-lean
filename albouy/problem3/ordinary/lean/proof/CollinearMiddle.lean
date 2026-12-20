import CollinearContact

/-! One fixed body lies strictly between the others at every represented real position. -/
namespace Three.Collinear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {σ : Edge → ℝ} {J : V ℝ → Prop} {U : V ℝ}


/-- The index is the long edge, with the middle body opposite it. -/
def Between (j : Edge) (x : Point) :=
  dist x j=dist x (Axial.left j)+dist x (Axial.right j)

lemma total (v : m.Valid r) (d : Order σ r.1.pair) :
    dist r.1.pair .x+σ .y*dist r.1.pair .y=σ .z*dist r.1.pair .z := by
  have f (j) : (σ j*dist r.1.pair j) • bearing .x r.1.pair=B j r.1.pair := by
    rw [mul_comm,mul_smul,←d j,bearing,unnorm _ (Place.positive v j).ne']
  have a : dist r.1.pair .x • bearing .x r.1.pair=B .x r.1.pair :=
    unnorm _ (Place.positive v .x).ne'
  apply smul_left_injective ℝ
    (show bearing .x r.1.pair≠0 from Place.nonzero (base_ne v .x) (Place.positive v .x).ne')
  dsimp only
  rw [add_smul,a,f .y,f .z]
  rfl

theorem middle (l : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime) (s : Ruler.Straight S) :
    ∃ j, ∀ r∈S, Between j r.1.pair := by
  obtain ⟨U,k,_⟩ := Jacobi.generic (W:=relative '' S) ((same_prime l).mp p)
  have w : Ruler.At m h ℓ S (germAt U) := ⟨l,k⟩
  obtain ⟨σ,g,d⟩ := Collinear.actual w s
  have e (r) (i : r∈S) := total (w.valid r i) (d r i)
  rcases g.2 .y with a|a <;> rcases g.2 .z with b|b
  · refine ⟨.z,fun r i => ?_⟩
    have v := e r i
    rw [a,b,one_mul,one_mul] at v
    simp only [Between,Axial.left,Axial.right]
    linarith
  · refine ⟨.z,fun r i => ?_⟩
    have v := e r i
    rw [a,b,one_mul,neg_one_mul] at v
    have p := Place.positive (w.valid r i)
    exact False.elim (by linarith [p .x,p .y,p .z])
  · refine ⟨.x,fun r i => ?_⟩
    have v := e r i
    rw [a,b,one_mul,neg_one_mul] at v
    simp only [Between,Axial.left,Axial.right]
    linarith
  refine ⟨.y,fun r i => ?_⟩
  have v := e r i
  rw [a,b,neg_one_mul,neg_one_mul] at v
  simp only [Between,Axial.left,Axial.right]
  linarith

end
end Three.Collinear
