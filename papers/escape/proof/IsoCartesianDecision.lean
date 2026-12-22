import IsoCartesianLift

/-! Three equal lengths, or two equal masses and two orthogonal spans. -/
namespace Three.IsoCartesian
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Axial IsoSample
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {t : Edge} {F : E → E} {r : Snapshot}


variable [LinearOrder E] [IsStrictOrderedRing E]

lemma same_base (z : φ (IsoJets.straight m t)=φ (IsoJets.baseForce m t)) :
    base φ t=side φ t := by
  have y:=normalized φ m t
  rw [z,sub_self,mul_zero] at y
  have v:=sub_eq_zero.mp ((mul_eq_zero.mp y.symm).resolve_left (scalar_ne φ (core_pos m t).ne'))
  have k : base φ t/side φ t=1 :=
    (Odd.strictMono_pow (by decide : Odd 3)).injective (by rw [←v,one_pow])
  exact (div_eq_one_iff_eq (show side φ t≠0 from Place.radius φ _)).mp k

lemma force_of_distinct (roots : Umbilic.Roots E) (d : Law F)
    (u : ∀ f,F (φ f)=φ (m.derivative f)) (e : sameSide φ t)
    (z : twin m t≠Jacobi.opposite m (Axial.right t)) :
    φ (IsoJets.straight m t)=φ (IsoJets.baseForce m t) := by
  have a:=realize d u e
  unfold shape at a
  have j : 1-scalar φ (delta m t)^2≠0 := by
    simpa only [map_sub,map_one,map_pow] using scalar_ne φ (difference m t)
  have k:=ratio_pos m t
  have c : 1+scalar φ (massRatio m t)≠0 := by
    simpa only [map_add,map_one] using
      scalar_ne φ (show 1+massRatio m t≠0 by positivity)
  have g : 10+scalar φ (massRatio m t)≠0 := by
    simpa only [map_add,map_ofNat] using
      scalar_ne φ (show 10+massRatio m t≠0 by positivity)
  exact a.rigid roots (scalar_ne φ (distinct z)) j (scalar_ne φ (core_pos m t).ne')
    (fixed u _) (fixed u _) c g (Place.radius φ _) (length_of_same e) (normalized φ m t) (radial φ m t)

theorem branch (roots : Umbilic.Roots E) (d : Law F)
    (u : ∀ f,F (φ f)=φ (m.derivative f)) (e : sameSide φ t) :
    base φ t=side φ t ∨
      twin m t=Jacobi.opposite m (Axial.right t) ∧ IsoJets.Four t φ := by
  by_cases s : φ (IsoJets.straight m t)=φ (IsoJets.baseForce m t)
  · exact .inl (same_base s)
  have k:=not_ne_iff.mp (fun z=>s (force_of_distinct roots d u e z))
  have n : scalar φ (delta m t)=0 := by
    rw [delta,IsoJets.equal_masses k,sub_self,zero_div,map_zero]
  have a:=realize d u e
  unfold shape at a
  obtain ⟨b,c,g⟩:=a.orthogonal n s
  exact .inr ⟨k,zero_of_same e,by rw [map_dot,b],by rw [map_dot,c],by rw [map_dot,g]⟩

end
end Three.IsoCartesian
