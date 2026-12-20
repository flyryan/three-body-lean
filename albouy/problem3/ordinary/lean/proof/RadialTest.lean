import RadialWhirl

/-! A polynomial test in positions for a common angular velocity to
change the squared angular momentum. Evaluation at coincident trial
positions will only be used to test this polynomial for nonvanishing. -/
namespace Three.RealPhase.Data.Radial
noncomputable section
open Three.Radial Symmetry MvPolynomial Restriction

section
variable {A B : Type} [CommRing A] [CommRing B]

def gainSq (d b c e : A) (l a x y : V A) :=
  2*(l ⋆₃ (x ×₃ (a ×₃ (d • (c • x + b • y)))+y ×₃ (a ×₃ (d • (b • x + e • y)))))

lemma map_gain (φ : A →+* B) (d b c e : A) (l a x y : V A) :
    φ (gainSq d b c e l a x y)=gainSq (φ d) (φ b) (φ c) (φ e)
      (φ ∘ l) (φ ∘ a) (φ ∘ x) (φ ∘ y) := by
  simp only [gainSq,map_mul,map_ofNat,map_dot,map_addv,map_cross,smap]
end

variable (m : Data) (ℓ a : V ℝ)
def test : R := gainSq (C m.det⁻¹) (C (m.m₂⁻¹)) (C (m.m₂⁻¹+m.m₃⁻¹)) (C (m.m₁⁻¹+m.m₂⁻¹))
  (C ∘ ℓ) (C ∘ a) Xd Yd

lemma read_test (x y : V ℝ) : eval (pack x y) (test m ℓ a)=
    gainSq (m.det⁻¹) (m.m₂⁻¹) (m.m₂⁻¹+m.m₃⁻¹) (m.m₁⁻¹+m.m₂⁻¹) ℓ a x y := by
  rw [test,map_gain,eval_C,eval_C,eval_C,eval_C,
    show eval (pack x y) ∘ (C ∘ ℓ)=ℓ from funext fun _ => eval_C _,
    show eval (pack x y) ∘ (C ∘ a)=a from funext fun _ => eval_C _,
    show eval (pack x y) ∘ Xd=x from funext fun _ => eval_X _,
    show eval (pack x y) ∘ Yd=y from funext fun _ => eval_X _]

lemma trial (l : ℓ≠0) (u : a≠0) (v : ℓ ⋆₃ a=0) : test m ℓ a≠0 := by
  intro k
  have z := read_test m ℓ a (ℓ+a) 0
  rw [k,map_zero,gainSq,zero_cross,add_zero,smul_zero,add_zero,cross_scaled,
    cross_scaled,cross_scaled,cross_scaled,double_cross,dot_mul,dot_mul,dot_sub,
    dot_mul,dot_mul,v,mul_zero,zero_sub,add_dot,dot_add,v,zero_add,add_zero] at z
  exact (mul_ne_zero (by norm_num : (2:ℝ)≠0) (mul_ne_zero (inv_pos.mpr m.det_pos).ne'
    (mul_ne_zero (add_pos (inv_pos.mpr m.h₂) (inv_pos.mpr m.h₃)).ne'
      (neg_ne_zero.mpr (mul_ne_zero (norm_positive u).ne' (norm_positive l).ne'))))) z.symm

lemma unrestricted (h : ℝ) : positionEquations (m.shell h ℓ)=⊥ := by
  have p := (m.shell_real h ℓ).2.2.2.1
  have := Tilt.pos_prime (Set.Subset.refl _) p
  apply Ideal.height_eq_zero_iff_eq_bot.mp
  have b := Freedom.lower (Set.Subset.refl _) p (Shape.triangle m h ℓ)
  rw [(m.shell_real h ℓ).2.2.2.2] at b
  exact le_antisymm ((ENat.add_le_add_iff_right (by norm_num : (4:ℕ∞)≠⊤)).mp
    (by rw [zero_add];exact b)) bot_le

end
end Three.RealPhase.Data.Radial
