import JetCircuit

/-! Lift integer directional derivatives to the strict real differential.
Right-inverse columns may be scaled separately to clear denominators. -/
namespace Three.OneJet
open Filter Topology

def Expr.dir (x h : Row ℤ) : Expr → ℤ
  | var i => h i
  | plus a b => dir x h a + dir x h b
  | times a b => read x a * dir x h b + read x b * dir x h a
  | scale z a => z * dir x h a

noncomputable section
def real (x : Row ℤ) : Row ℝ := fun i => x i
def run (F : Row Expr) (x : Row ℝ) : Row ℝ := fun i => Expr.read x (F i)

lemma cast_read (x : Row ℤ) (e : Expr) :
    Expr.read (real x) e = ((Expr.read x e : ℤ) : ℝ) :=
  (Expr.map (Int.castRingHom ℝ) x e).symm

lemma strict (x : Row ℤ) (e : Expr) :
    ∃ L : Row ℝ →L[ℝ] ℝ, HasStrictFDerivAt (fun y => Expr.read y e) L (real x) ∧
      ∀ h, L (real h) = (Expr.dir x h e : ℝ) := by
  induction e with
  | var i => exact ⟨_,hasStrictFDerivAt_apply _ _,fun _ => rfl⟩
  | plus a b p q =>
    obtain ⟨A,u,r⟩ := p
    obtain ⟨B,v,s⟩ := q
    exact ⟨_,u.add v,fun h => by simp [Expr.dir,r,s]⟩
  | times a b p q =>
    obtain ⟨A,u,r⟩ := p
    obtain ⟨B,v,s⟩ := q
    exact ⟨_,u.mul v,fun h => by simp [Expr.dir,r,s,cast_read]⟩
  | scale z a p =>
    obtain ⟨A,u,r⟩ := p
    exact ⟨_,u.const_mul (z:ℝ),fun h => by simp [Expr.dir,r]⟩

def Rank (F : Row Expr) (x : Row ℤ) :=
  ∀ j : Slot, ∃ h : Row ℤ, ∃ z : ℤ, z ≠ 0 ∧
    ∀ i, Expr.dir x h (F i) = if i = j then z else 0

theorem Rank.open_map {F : Row Expr} {x : Row ℤ} (p : Rank F x) :
    map (run F) (𝓝 (real x)) = 𝓝 (run F (real x)) := by
  choose L a b using fun i => strict x (F i)
  let T := ContinuousLinearMap.pi L
  have d : HasStrictFDerivAt (run F) T (real x) := hasStrictFDerivAt_pi.mpr a
  apply d.map_nhds_eq_of_surj
  apply Submodule.eq_top_iff'.mpr
  intro y
  rw [← Finset.univ_sum_single y]
  refine Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨h,z,nz,e⟩ := p j
  have ne : (z : ℝ) ≠ 0 := by exact_mod_cast nz
  refine ⟨(y j / z) • real h,?_⟩
  change T _ = _
  rw [map_smul]
  funext i
  by_cases k : i = j <;> simp [T,b,e,k,ne]

end
end Three.OneJet
