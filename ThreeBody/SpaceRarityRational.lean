module

public import ThreeBody.SpaceRarityPlace

/-! # Rational data in the residue field -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

open IsLocalRing
namespace Place

/-- This predicate specifies an integral rational number in one residue class.
The denominator is not required to be reduced. -/
def Class (p a : ℕ) (k : ℝ) : Prop :=
  ∃ n d : ℕ, k*d=n ∧ ¬p∣d ∧ n%p=(a*d)%p

variable {p a : ℕ} {V : ValuationSubring ℝ} [CharP (Fiber V) p]

theorem pin {k : ℝ} (h : Class p a k) :
    ∃ u : V, (u:ℝ)=k ∧ residue V u=a := by
  obtain ⟨n,d,he,hd,hr⟩ := h
  have hd₀ : (d:Fiber V)≠0 := mt (CharP.cast_eq_zero_iff _ p d).mp hd
  by_cases hk : k∈V
  · let u : V := ⟨k,hk⟩
    refine ⟨u,rfl,?_⟩
    have hu : u*(d:V)=n := by
      apply Subtype.ext
      change V.toSubring.subtype (u*(d:V))=V.toSubring.subtype n
      rw [map_mul,map_natCast,map_natCast]
      exact he
    apply mul_right_cancel₀ hd₀
    rw [←map_natCast (residue V) d,←map_mul,hu,map_natCast,map_natCast,←Nat.cast_mul]
    exact (CharP.natCast_eq_natCast _ p).mpr hr
  obtain ⟨u,hu,hz⟩ := invert hk
  have hn : k≠0 := by
    rintro rfl
    exact hk (zero_mem _)
  have hv : (d:V)=u*n := by
    apply Subtype.ext
    change V.toSubring.subtype (d:V) = V.toSubring.subtype (u*n)
    rw [map_mul,map_natCast,map_natCast]
    change (d:ℝ)=(u:ℝ)*n
    rw [hu,←he,inv_mul_cancel_left₀ hn]
  exact (hd₀ (by rw [←map_natCast (residue V) d,hv,map_mul,hz,zero_mul])).elim

/-- A rational offset that is integral at the chosen place reduces to
one of p ordinary residues, even if the ambient residue field is larger. -/
theorem finite [Fact p.Prime] (r : V) {q : ℚ} (h : (r:ℝ)=q) :
    ∃ n : ℕ, n<p ∧ residue V r=n := by
  have hr : r*q.den=(q.num:V) := by
    apply Subtype.ext
    change V.toSubring.subtype (r*q.den) = V.toSubring.subtype (q.num:V)
    rw [map_mul,map_natCast,map_intCast]
    change (r:ℝ)*q.den=q.num
    rw [h,Rat.cast_def,div_mul_cancel₀ _ (by exact_mod_cast q.den_ne_zero)]
  have hm := congrArg (residue V) hr
  rw [map_mul,map_natCast,map_intCast] at hm
  have hd : (q.den:Fiber V)≠0 := by
    intro h₀
    have hc := (q.isCoprime_num_den.map (Int.castRingHom (Fiber V))).ne_zero_or_ne_zero
    simp only [map_natCast] at hc
    change (q.num:Fiber V)≠0 ∨ (q.den:Fiber V)≠0 at hc
    exact hc.elim (fun h₁ => h₁ (by rw [←hm,h₀,mul_zero])) (fun h₁ => h₁ h₀)
  let x : ZMod p := (q.num:ZMod p)/q.den
  let f := ZMod.castHom (dvd_refl p) (Fiber V)
  refine ⟨x.val,x.val_lt,?_⟩
  rw [←map_natCast f x.val,ZMod.natCast_zmod_val]
  change _ = f ((q.num:ZMod p)/q.den)
  rw [map_div₀,map_natCast,map_intCast,eq_div_iff hd]
  exact hm

end Place

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
