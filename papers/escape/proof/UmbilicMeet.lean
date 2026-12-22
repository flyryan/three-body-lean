import UmbilicCommon

/-! A common formal zero forces the plane normal to be horizontal.
It also determines its projected intercept. -/
namespace Three.Umbilic
noncomputable section
open Pole

variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {c : ℝ →+* E} {m : Model E} {i j : I} {D : E → E} {a : V E}
  {R : Subring E} {Q : Ideal R}

namespace Site
variable (s : Site m D i Q) (v : Slice c m D a) (g : m.Geometry c) (p : m.Positive)
include s v g p

lemma distance (r : Vanish Q (m.r j)) {w : V E} (t : m.p j ⋆₃ w=1) :
    Vanish Q (m.p j ⋆₃ (m.x-m.ρ • w)) := by
  have h := r.power 1
  change Vanish Q (m.r j ^ 2) at h
  rw [g.length] at h
  have b := h.remove (s.base _ (killInv v.dir.law (g.ll j _ v.dir))) (p.coeff j).ne'
  rw [dot_sub,dot_mul,t,mul_one,←neg_sub]
  simpa only [neg_one_mul] using b.lmul (R.neg_mem R.one_mem)

theorem common (k : j≠i) (r : Vanish Q (m.r j)) :
    a ⋆₃ m.x=m.ρ*(a ⋆₃ outer (m.p i) (m.p j)) ∧ a 2=0 := by
  let y := outer (m.p i) (m.p j)
  let z := m.ρ • y
  have e : z 2=0 := by
    rw [show z=m.ρ • outer (m.p i) (m.p j) from rfl,Pi.smul_apply,
      outer_flat (g.flat _) (g.flat _),smul_zero]
  have h := g.split i j k.symm
  obtain ⟨b,d,l⟩ := meet (g.unit i) (g.unit j) h
  have u (q) : Members R (m.p q) := fun j => s.base _ (congrFun (g.lp q _ v.dir) j)
  have t : D ∘ (m.p i ×₃ m.p j)=0 := by
    rw [dif_cross v.dir.law,g.lp i _ v.dir,g.lp j _ v.dir,zero_cross,cross_zero,zero_add]
  obtain ⟨h₀,h₁⟩ := Vanish.horizontal (u _) (u _) (g.flat _) (g.flat _) h
    (s.base _ (killInv v.dir.law (congrFun t 2))) (s.distance v g p s.zero b) (s.distance v g p r d)
  have dz : D ∘ z=0 := by
    rw [show z=m.ρ • y from rfl,dif_const_smul v.dir.law v.size,
      show D ∘ y=0 from fixed_outer v.dir.law (g.lp _ _ v.dir) (g.lp _ _ v.dir),smul_zero]
  have dρ : D (m.x ⋆₃ m.x)=0 := by rw [g.size,two v.dir.law,v.size,mul_zero]
  have t₁ := Vanish.eliminate s v.dir.law e dz v.fixed v.offset dρ h₀ h₁
  have t₂ : m.x ⋆₃ m.x < z ⋆₃ z := by
    rw [g.size,show z=m.ρ • y from rfl,mul_dot,dot_mul,pow_two,←mul_assoc]
    exact lt_mul_of_one_lt_right (mul_pos p.rho p.rho) l
  have w := negative t₂ t₁
  rw [show z=m.ρ • y from rfl,dot_mul] at w
  exact w
end Site

#print axioms Site.common
end
end Three.Umbilic
