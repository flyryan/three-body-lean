import SweepTorque

/-! At height six, containment in a plane forces a component of the
joint level with that plane. Invariance follows by minimality. -/
namespace Three.RealPhase.Data.Flat
noncomputable section
open Three.RealPhase.Data.Frame
variable {m : Data} {h : ℝ} {n ℓ : V ℝ} {P : Ideal Phase} {S : Set Snapshot}

theorem lower (p : P.IsPrime) (g : n≠0) (e : m.joint h ℓ ⊔ planeIdeal n≤P) :
    6≤P.height := by
  obtain ⟨j,b⟩ := sup_le_iff.mp e
  exact rank6 m p g (b (normal_mem (by simp [columns,Xcol])))
    (b (normal_mem (by simp [columns,Ycol])))
    (b (normal_mem (by simp [columns]))) (b (normal_mem (by simp [columns]))) j

theorem component (p : P.IsPrime) (g : n≠0) (e : m.joint h ℓ ⊔ planeIdeal n≤P)
    (t : P.height≤6) : P∈(m.joint h ℓ ⊔ planeIdeal n).minimalPrimes := by
  refine ⟨⟨p,e⟩,?_⟩
  intro Q v i
  by_contra k
  have a := rank_step p v.1 (lt_of_le_not_ge i k) (n:=5) (by norm_num;exact t)
  have z := (lower v.1 g v.2).trans a
  norm_num at z

lemma below (s : S ⊆ m.shell h ℓ) (a : ∀ r∈S, inPlane n r) :
    m.joint h ℓ ⊔ planeIdeal n≤equationsOf S := by
  refine sup_le (level_below s) (Ideal.span_le.mpr ?_)
  rintro _ ⟨x,u,rfl⟩ _ ⟨r,k,rfl⟩
  exact (plane_columns (s k).1).mp (a _ k) _ u

lemma stable (m : Data) (h : ℝ) (ℓ n : V ℝ) :
    m.Invariant (m.joint h ℓ ⊔ planeIdeal n) := by
  intro f hf
  obtain ⟨a,u,b,v,rfl⟩ := Submodule.mem_sup.mp hf
  rw [m.law.add]
  exact Submodule.mem_sup.mpr ⟨_,m.joint_stable h ℓ _ u,_,plane_stable m n _ v,rfl⟩

theorem suffices_plane (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (t : (cartEquations S).height≤6) (c : m.algebraicOnEnergy h S) (g : n≠0)
    (a : ∀ r∈S, inPlane n r) : m.Persists S := by
  have v : ∀ r∈S, m.Valid r := fun _ k => (s k).1
  rw [cartesian_count v] at t
  exact (set_iff v (physical_closed s c)).mpr (stable_prime sc m.law (stable m h ℓ n)
    (component ((same_prime s).mp p) g (below s a) t))

end
end Three.RealPhase.Data.Flat
