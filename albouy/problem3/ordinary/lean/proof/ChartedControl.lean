import ChartedField

/-! The practical hypotheses to test on each rescaled velocity chart. -/
namespace Three.Charted
noncomputable section
open ZPlane ZPlane.Body ZPlane.UV LogPole
variable {K L : Type*} [Field K] [Field L] {ι : K →+* L}
  {a b d t x y : L} {u e v : K} {S : Subring L} {p f : UV K} {P : Body K}
variable {F : Type*} [Field F] {g : UV L →+* F} {D : UV K → UV K} {δ : F → F}


structure Local (ι : K →+* L) (b d t : L) (S : Subring L) : Prop where
  param : Branch.Parameter S t
  bn : b≠0
  denom : ∀ x, LogPole.Clears S t (ι x)
  scale : LogPole.Clears S t b⁻¹
  factor : d∈S

structure Control (S : Subring L) (t : L) (g : UV L →+* F) (δ : F → F) : Prop where
  positions : ∀ x∈S, δ (pos g x)∈target g S
  vel₁ : δ (g U)∈target g S
  vel₂ : δ (g UV.V)∈target g S
  direction : Multiple (target g S) (pos g t) (δ (pos g t))

lemma bound (t₀ : Local ι b d t S) (h : Lift ι b d g D δ)
    (k : Control S t g δ) (m : p≠0) (l : D p=f*p) :
    c d*subUV ι b f∈charts S := by
  have a := t₀.param
  let _ := a.fin
  apply ambient h.inj h.law a.mem a.ne a.red
    (invariant h.law k.positions k.vel₁ k.vel₂) k.direction
    (all_clear a.mem t₀.denom t₀.scale p)
    (scale_clear a.mem t₀.denom t₀.scale t₀.factor f)
    ((map_ne_zero_iff _ h.inj).mpr ((map_ne_zero_iff _ (sub_injective ι t₀.bn)).mpr m))
  rw [h.chain,l,map_mul,map_mul,map_mul,mul_assoc]
  rfl

theorem cofactor [CharZero F] (t₀ : Local ι b d t S) (j : Function.Injective g) (d₀ : Law D)
    (k : ∀ δ, Lift ι b d g D δ → Control S t g δ)
    (m : p≠0) (l : D p=(c u+c e*P.wedge)*p) :
    d*b⁻¹*ι e*ι P.r∈S ∧ d*b⁻¹*ι e*ι P.x∈S := by
  obtain ⟨δ,h⟩ := lift_exists j t₀.bn ι d d₀
  exact linear (bound t₀ h (k _ h) m l)

end
end Three.Charted
