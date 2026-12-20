import JacobiLimited

/-! A rank bound transfers whenever every derivation annihilating one vector
also annihilates the other. -/
namespace Three.Jacobi
noncomputable section
open Umbilic RealPhase RealPhase.Fibre
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {c : ℝ →+* E} {r x : V E}

lemma span {u v w : V E} (h : (u ×₃ v) ⋆₃ w=0) (n : u ×₃ v≠0) :
    ∃ a b : E, w-a • u-b • v=0 := by
  let d := (u ×₃ v) ⋆₃ (u ×₃ v)
  have k : d≠0 := (Umbilic.pos n).ne'
  let a := (u ⋆₃ w)*(v ⋆₃ v)-(v ⋆₃ w)*(u ⋆₃ v)
  let b := (v ⋆₃ w)*(u ⋆₃ u)-(u ⋆₃ w)*(v ⋆₃ u)
  refine ⟨a/d,b/d,?_⟩
  have t := spatial_basis u v (u ×₃ v) w
  rw [h,zero_smul,add_zero,double_cross,cross_double] at t
  apply (smul_eq_zero.mp (show d • (w-(a/d) • u-(b/d) • v)=0 from ?_)).resolve_left k
  change d • w=_ at t
  rw [smul_sub,smul_sub,t,smul_smul d (a/d),smul_smul d (b/d),
    mul_div_cancel₀ _ k,mul_div_cancel₀ _ k]
  funext i
  simp only [a,b,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  ring

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma preserve {A B : E → E} (a : Delta c A) (b : Delta c B) (t : E)
    (k : ∀ D, Delta c D → D ∘ r=0 → D ∘ x=0)
    (h : B ∘ r=t • (A ∘ r)) : B ∘ x=t • (A ∘ x) :=
  sub_eq_zero.mp (k _ (b.sub (a.scale t)) (sub_eq_zero.mpr h))

theorem transfer (l : Limited c r) (k : ∀ D, Delta c D → D ∘ r=0 → D ∘ x=0) :
    Limited c x := by
  intro A B C a b t
  by_cases p : A ∘ r=0
  · rw [k _ a p,zero_cross,zero_dot]
  by_cases q : (A ∘ r) ×₃ (B ∘ r)=0
  · obtain ⟨e,w⟩ := Symmetry.Gram.Coordinates.proportional q (Umbilic.pos p).ne'
    rw [preserve a b e k w,cross_scaled,cross_self,smul_zero,zero_dot]
  obtain ⟨u,v,y⟩ := span (l _ _ _ a b t) q
  have s : C ∘ x-u • (A ∘ x)-v • (B ∘ x)=0 :=
    k _ ((t.sub (a.scale u)).sub (b.scale v)) y
  rw [sub_eq_iff_eq_add.mp (sub_eq_zero.mp s),dot_add,dot_mul,dot_mul,cross_dot_l,
    cross_dot_r,mul_zero,mul_zero,zero_add]

end
end Three.Jacobi
