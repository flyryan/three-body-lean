import HodographChord

/-! A fixed antipodal direction cannot persist. The chord parameter is moved by time. -/
namespace Three.Hodograph
noncomputable section
open RealPhase RealPhase.Data RealPhase.Fibre Umbilic Place
variable {E : Type} [Field E] {c : ℝ →+* E} {D : E → E}
  {N U H n v : V E} {R k s : E}


namespace Anchor
variable (a : Motion D k R N U H) (b : Anchor D k N U H n v)
include a b

lemma nonzero [CharZero E] : N+n≠0 := by
  intro e
  have l := dif_add a.law N n
  have f : D ∘ (0 : V E) = 0 := funext fun _ => a.law.zero
  rw [e,f,b.held,add_zero] at l
  have p := a.divided
  rw [←l,smul_zero,add_zero] at p
  have z : H=0 := by
    rw [a.spin,←p,scaled_cross,cross_scaled,cross_self,smul_zero,smul_zero]
  rw [←b.shared a z,←two_smul E,smul_eq_zero] at e
  exact a.normal_ne (e.resolve_left two_ne_zero)

lemma varies [CharZero E] (y : U-v=s • (N+n)) : D s≠0 := by
  intro o
  have g := dif_sub a.law U v
  rw [y,dif_smul a.law,o,zero_smul,zero_add,dif_add a.law,b.held,add_zero,a.force,
    b.still,sub_zero] at g
  have q := congrArg (fun x => N ⋆₃ x) g
  change N ⋆₃ (s • (D ∘ N))=N ⋆₃ ((-k/R^2) • N) at q
  rw [dot_mul,dot_mul,a.tangent,a.unit,mul_one,mul_zero] at q
  exact div_ne_zero (neg_ne_zero.mpr a.mass) (pow_ne_zero 2 a.size) q.symm

theorem parameter [LinearOrder E] [IsStrictOrderedRing E] :
    ∃ s, U-v=s • (N+n) ∧ D s≠0 := by
  obtain ⟨s,h⟩ := Symmetry.Gram.Coordinates.proportional (b.chord a)
    (Umbilic.pos (b.nonzero a)).ne'
  exact ⟨s,h,b.varies a h⟩

end Anchor

end
end Three.Hodograph
