import CurveSign

/-! Choose a point missing finitely many planes through the origin. -/
namespace Three.Curve
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Incidence MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}
  {Q : Ideal CartesianRing} {d : ℕ} {W : Set (V ℝ)}


lemma common (n u : V ℝ) : ∃ e : V ℝ, e≠0 ∧ e ⋆₃ n=0 ∧ e ⋆₃ u=0 := by
  by_cases a : u ×₃ n=0
  · by_cases k : u=0
    · obtain ⟨e,d,v⟩ := perpendicular n
      exact ⟨e,d,v,by rw [k,dot_comm,zero_dot]⟩
    obtain ⟨t,rfl⟩ := tilt_real k a
    obtain ⟨e,d,v⟩ := perpendicular u
    exact ⟨e,d,by rw [dot_mul,v,mul_zero],v⟩
  exact ⟨_,a,cross_dot_r u n,cross_dot_l u n⟩

lemma missing (f : W.Finite) (b : ∀ n∈W, n≠0) :
    ∃ z : V ℝ, ∀ n∈W, n ⋆₃ z≠0 := by
  classical
  let l : V ℝ → Normals := fun n => (C ∘ n) ⋆₃ X
  have c (n z : V ℝ) : eval z (l n)=n ⋆₃ z := by
    rw [show l n=(C ∘ n) ⋆₃ (X : V Normals) from rfl,map_dot,
      show eval z ∘ (C ∘ n : V Normals)=n from funext fun _ => eval_C _,
      show eval z ∘ (X : V Normals)=z from funext fun _ => eval_X _]
  have a : ∏ n ∈ f.toFinset, l n ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun n i v => ?_
    have e := c n n
    rw [v,map_zero] at e
    exact (norm_positive (b n (f.mem_toFinset.mp i))).ne e
  by_contra! d
  apply a
  apply MvPolynomial.funext
  intro z
  obtain ⟨n,j,k⟩ := d z
  rw [map_prod,map_zero]
  exact Finset.prod_eq_zero (f.mem_toFinset.mpr j) ((c n z).trans k)

def off (x z : V ℝ) (W : Set (V ℝ)) :=
  ∀ u∈W, ∃ e : V ℝ, e ⋆₃ x=0 ∧ e ⋆₃ u=0 ∧ e ⋆₃ z≠0

lemma choice (x y : V ℝ) (f : W.Finite) : ∃ z : V ℝ, off x z W ∧ off y z W := by
  choose e a b d using common
  obtain ⟨z,r⟩ := missing ((f.image (e x)).union (f.image (e y))) (by
    rintro _ (⟨u,_,rfl⟩|⟨u,_,rfl⟩) <;> apply a)
  exact ⟨z,fun u k => ⟨_,b x u,d x u,r _ (Or.inl ⟨_,k,rfl⟩)⟩,
    fun u k => ⟨_,b y u,d y u,r _ (Or.inr ⟨_,k,rfl⟩)⟩⟩

end
end Three.Curve
