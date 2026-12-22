import ScaleFieldPivot

/-! Actual Newtonian jet columns at a fixed separated position. -/
namespace Three.ScaleField
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open MvPolynomial ScaleRay Sampled
variable {n : ℕ} {q : Point}

/-- At fixed relative position, every recorded coordinate at the initial instant
is a polynomial in the six free velocities. The time coordinate starts at zero. -/
def fixed (q : Point) (n : ℕ) : Sampled.Var n → Three.Poly ℝ
  | none => 0
  | some (_, .inl i) => C (q i)
  | some (_, .inr (.inl i)) => X i
  | some (_, .inr (.inr (.inl i))) => C (RealPhase.dist q (ix i))
  | some (_, .inr (.inr (.inr i))) => C (RealPhase.dist q (ix i))⁻¹

theorem represents (m : Data) (a : Apart q) (v : Point) (j : Sampled.Var n) :
    eval v (fixed q n j) = mark (n:=n) 0 (fun _ => m.restore (q,v)) j := by
  rcases j with _ | ⟨i,k⟩
  · exact map_zero _
  change _ = observe (relative (m.restore (q,v))) (symbols k)
  rw [m.rel_restore]
  change _ = sample q v (symbols k)
  rw [sample_eq a]
  rcases k with i|i|i|i
  · rw [fixed,eval_C,symbols,at_C,value_Q]
  · rw [fixed,eval_X,symbols,at_X]
  · rw [fixed,eval_C,symbols,at_C,value_ρ]
  · rw [fixed,eval_C,symbols,at_C,value_inv]

def reading (q : Point) (f : Sampled.Poly n) : Three.Poly ℝ :=
  eval₂Hom C (fixed q n) f

theorem at_open (m : Data) (a : Apart q) (v : Point) (f : Sampled.Poly n) :
    point (n:=n) 0 (fun _ => m.restore (q,v)) f = eval v (reading q f) := by
  have e : (eval v).comp (eval₂Hom C (fixed q n)) =
      point 0 (fun _ => m.restore (q,v)) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      rw [RingHom.comp_apply,eval₂Hom_C,eval_C,point,eval_C]
    · intro j
      rw [RingHom.comp_apply,eval₂Hom_X',point,eval_X,represents m a]
  rw [←e]
  rfl

theorem base (m : Data) (v q : Point) (x : ℝ) :
    Path.speed.launch (m.restore (q,v)) x = m.restore (q,x • v) := by
  change (times3 1 (m.body q),times3 x (m.body v)) = (m.body q,m.body (x • v))
  rw [unit3,body_scale]

theorem columns (m : Data) (a : Apart q) (c : Fin n → ℝ)
    {ι : Type} (f : ι → Sampled.Poly n) :
    Entries (fun v => Path.speed.matrix m (m.restore (q,v)) c f) := by
  intro k j
  refine ⟨reading q ((Sampled.D m c)^[k] (f j)),fun v x _ => ?_⟩
  simp only [Path.matrix,base]
  exact at_open m a _ _

end
end Three.ScaleField
