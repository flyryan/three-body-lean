import RadialTest

/-! Two transverse angular-velocity changes. A polynomial identity
on the real joint level would hold on all trial positions. -/
namespace Three.RealPhase.Data.Radial
noncomputable section
open Three.Radial Symmetry MvPolynomial Restriction

variable (m : Data) (h : ℝ) {ℓ : V ℝ}

lemma changeS (l : ℓ≠0) :
    ∃ a, whirl m a (m.H-sc h)=0 ∧ whirl m a (m.S-sc (ℓ ⋆₃ ℓ))∉Full m h ℓ := by
  obtain ⟨v,n,t⟩ := Data.perpendicular ℓ
  have u : ℓ ×₃ v≠0 := by
    intro z
    have k := cross_sq ℓ v
    rw [z,zero_dot,dot_comm ℓ v,t,zero_pow (by decide),sub_zero] at k
    exact (mul_ne_zero (norm_positive l).ne' (norm_positive n).ne') k.symm
  refine ⟨m.L ×₃ (sc ∘ v),by rw [whirl_H,dot_comm,cross_dot_l],?_⟩
  intro q
  apply trial m ℓ _ l u (by rw [dot_comm,cross_dot_l])
  apply Ideal.mem_bot.mp
  rw [←unrestricted m ℓ h]
  intro r i
  have j := q _ (Set.mem_image_of_mem _ i)
  rw [whirl_S] at j
  change observe (relative r) (gainSq (sc m.det⁻¹) (sc m.m₂⁻¹)
    (sc (m.m₂⁻¹+m.m₃⁻¹)) (sc (m.m₁⁻¹+m.m₂⁻¹)) m.L (m.L ×₃ (sc ∘ v)) Xcol Ycol)=0 at j
  rw [map_gain,map_cross,read_scalar i.1,read_scalar i.1,read_scalar i.1,read_scalar i.1,
    read_angular i.1,i.2.2,show observe (relative r) ∘ (sc ∘ v)=v from funext fun _ => read_scalar i.1 _,
    (Tilt.read_pair i.1).1,(Tilt.read_pair i.1).2] at j
  rw [pair_eq,read_test]
  exact j

lemma changeH (l : ℓ≠0) : whirl m (sc ∘ ℓ) (m.H-sc h)∉Full m h ℓ := by
  obtain ⟨r,i,_⟩ := Shape.triangle m h ℓ
  intro q
  have j := q _ (Set.mem_image_of_mem _ i)
  rw [whirl_H,map_dot,read_angular i.1,i.2.2,
    show observe (relative r) ∘ (sc ∘ ℓ)=ℓ from funext fun _ => read_scalar i.1 _] at j
  exact (norm_positive l).ne' j

theorem all_clear (l : ℓ≠0) : Clear (Full m h ℓ) all := by
  intro g y
  obtain ⟨Q,q,b,t,r,j,f⟩ := spin_drop l y
  obtain ⟨a,k,z⟩ := changeS m h l
  obtain ⟨U,p,s,tU,i⟩ := drop_one (n:=1) (whirl_law m a) q (by norm_num;exact t) j (fun w => z (b w))
  obtain ⟨W,_,_,tW,i'⟩ := drop_one (n:=0) (whirl_law m (sc ∘ ℓ)) p (by simpa using tU) (i _ r k)
    (fun w => changeH m h l (b (s.le w)))
  have b₀ := Ideal.height_eq_zero_iff_eq_bot.mp (le_antisymm tW bot_le)
  apply all_free m g
  rw [←b₀]
  exact i' _ (i _ f (whirl_hold m a g)) (whirl_hold m _ g)

#print axioms single_clear
#print axioms all_clear
end
end Three.RealPhase.Data.Radial
