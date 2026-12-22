import ScaleScalarRate

/-! All iterated derivatives have representatives over the same scalar field on physical arcs. -/
namespace Three.ScaleScalar
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open MvPolynomial
variable {K : Subfield ℝ} {α : Type} {m : Data} {e : Edge} {n : ℕ} {c : Fin n → ℝ}
open Sampled

theorem differentiate (b : Mass K m) (a : ∀ i, c i ∈ K)
    {f : Sampled.Poly n} (h : f ∈ over K (Sampled.Var n)) :
    ∃ g ∈ over K (Sampled.Var n), Sampled.represents m c f g := by
  refine over_induction h (A:=fun f => ∃ g ∈ over K (Sampled.Var n),
    Sampled.represents m c f g) ?_ (letter b a) ?_ ?_ ?_
  · intro x _
    refine ⟨0,zero_mem _,?_⟩
    intro I p v u s t k
    simp only [watch,point,eval_C,map_zero]
    exact hasDerivAt_const _ _
  · rintro _ _ _ _ ⟨g,d,i⟩ ⟨w,z,j⟩
    exact ⟨_,add_mem d z,i.add j⟩
  · rintro _ _ ⟨g,d,i⟩
    refine ⟨-g,neg_mem d,?_⟩
    intro I p v u s t k
    simp only [map_neg]
    exact (i u s t k).neg
  · rintro _ _ f g ⟨x,d,i⟩ ⟨y,z,j⟩
    exact ⟨_,add_mem (mul_mem d g) (mul_mem f z),i.mul j⟩

def same (m : Data) (c : Fin n → ℝ) (f g : Sampled.Poly n) :=
  ∀ ⦃I p v⦄, m.CartesianMotion I p v → ∀ s t, t ∈ times I s c →
    watch p v s c t f = watch p v s c t g

theorem step {f g w : Sampled.Poly n} (j : same m c f g)
    (d : Sampled.represents m c g w) :
    same m c (Sampled.D m c f) w := by
  intro I p v u s t k
  have h : (fun y => watch p v s c y f) =ᶠ[𝓝 t] (fun y => watch p v s c y g) :=
    (times_open u.op).eventually_mem k |>.mono fun y l => j u s y l
  have b := Classical.choose_spec (Sampled.every m c f) u s t k
  exact b.unique ((d u s t k).congr_of_eventuallyEq h)

theorem iterates (b : Mass K m) (a : ∀ i, c i ∈ K)
    {f : Sampled.Poly n} (h : f ∈ over K (Sampled.Var n)) (k : ℕ) :
    ∃ g ∈ over K (Sampled.Var n), same m c ((Sampled.D m c)^[k] f) g := by
  induction k with
  | zero =>
    refine ⟨f,h,?_⟩
    intro I p v u s t e
    rfl
  | succ k ih =>
    obtain ⟨g,y,z⟩ := ih
    obtain ⟨w,r,d⟩ := differentiate b a y
    rw [Function.iterate_succ_apply']
    exact ⟨w,r,step z d⟩

end
end Three.ScaleScalar
