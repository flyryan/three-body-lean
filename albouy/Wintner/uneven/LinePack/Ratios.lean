module

public import LinePack.Boundary

@[expose] public section
noncomputable section
namespace LinePack
open LineGuard Four Tilt Beam Horizon Set Filter Topology
open scoped Matrix Classical
variable {m : Label→ℝ} {q v : ℝ→Row Label ℝ} {u : Row Label ℝ} {I : Set ℝ}
  {x y l G : ℝ}

/-- Only ratios enter the independence hypothesis, so it is independent of the
choice of unit of mass. -/
def FreeRatios (m : Vec ℝ) := AlgebraicIndependent ℚ (fun i : Fin 3=>m i.succ/m 0)

lemma FreeRatios.different (h : FreeRatios m) (p : 0<m 0) : Function.Injective m := by
  unfold FreeRatios at h
  have a (i : Fin 3) : m i.succ≠m 0 := by
    intro e
    have c : Transcendental ℚ (m i.succ/m 0):=h.transcendental i
    rw [e,div_self p.ne'] at c
    exact c isAlgebraic_one
  intro i j
  refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
  · exact fun _=>rfl
  · exact fun g=>(a _ g.symm).elim
  · exact fun g=>(a _ g).elim
  · intro e
    exact congrArg Fin.succ (h.injective (show m i.succ/m 0=m j.succ/m 0 by rw [e]))

lemma FreeRatios.perm (h : FreeRatios m) (p : ∀ i,0<m i) (π : Equiv.Perm Label) :
    FreeRatios (m ∘ π) := by
  apply LineGuard.parameters h
  let K:=IntermediateField.adjoin ℚ (Set.range (fun i : Fin 3=>m (π i.succ)/m (π 0)))
  have mem (j : Label) : m (π j)/m (π 0)∈K := by
    refine Fin.cases ?_ (fun i=>?_) j
    · rw [div_self (p _).ne']
      exact K.one_mem
    · exact IntermediateField.subset_adjoin ℚ _ ⟨i,rfl⟩
  have all (i : Label) : m i/m (π 0)∈K := by
    obtain ⟨j,rfl⟩:=π.surjective i
    exact mem j
  intro i
  change m i.succ/m 0∈K
  have r := K.div_mem (all i.succ) (all 0)
  rwa [div_div_div_cancel_right₀ (p (π 0)).ne'] at r

lemma FreeRatios.scaled (h : FreeRatios m) (g : G≠0) :
    FreeRatios (fun i=>G*m i) := by
  unfold FreeRatios at h ⊢
  simpa only [mul_div_mul_left _ _ g] using h

lemma FreeRatios.normal (h : FreeRatios m) (p : 0<m 0) :
    AlgebraicIndependent ℚ ![mass m 1/195,mass m 2/195,mass m 3/195] := by
  suffices e : ![mass m 1/195,mass m 2/195,mass m 3/195] =
      (fun i : Fin 3=>m i.succ/m 0) by rw [e];exact h
  have d (i : Label) : mass m i/195=m i/m 0 := by
    dsimp [mass,LineGuard.factor];field_simp
  rw [d,d,d]
  funext i
  fin_cases i <;> rfl

end LinePack
