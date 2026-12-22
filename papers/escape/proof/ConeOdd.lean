import ConeReplace

/-! Isolate one of the three inverse-distance terms on the cone.
The term coming from the multiplier b is essential. -/
namespace Three.System
noncomputable section
open MvPolynomial
variable {R K : Type} [Field R] [Field K] (M : System R K)
    {G b k : Poly K}

def shifted (e : Edge) (G b : Poly K) := M.F e G-C (M.pot e)*b
def OnPulse (e : Edge) (W p : Poly K) :=
  cut M.kin ((M.q e ⋆₃ M.q e)*M.D p-(M.q e ⋆₃ M.vel e)*p)=cut M.kin W

variable [CharZero K]

lemma shifted_fixed (hg : G∈M.H.L) (hb : Rigid M.P b) {σ : K →+* K} (s : Fixes M.P σ)
    {e} (eq : σ (M.rho e)=M.rho e) :
    MvPolynomial.map σ (M.shifted e G b)=M.shifted e G b := by
  rw [shifted,map_sub,M.weight_fixed hg s eq,map_mul,hb σ s,map_C,pot,map_div₀,eq,
    s.base _ (M.coupling e)]

lemma shifted_odd (hg : G∈M.H.L) (hb : Rigid M.P b) {σ : K →+* K} (s : Fixes M.P σ)
    {e} (eq : σ (M.rho e)= -M.rho e) :
    MvPolynomial.map σ (M.shifted e G b)= -M.shifted e G b := by
  rw [shifted,map_sub,M.weight_odd hg s eq,map_mul,hb σ s,map_C,pot,map_div₀,eq,
    s.base _ (M.coupling e),div_neg_eq_neg_div,map_neg]
  ring

lemma cone_odd (hg : G∈M.H.L) (hb : Rigid M.P b) (u : M.PairLaws G b k) (e : Edge) :
    ∃ t, cut M.kin (M.D t)=cut M.kin (2*M.shifted e G b) := by
  have f := M.H.holds
  have j := M.H.independent M.free M.dc
  have w : cut M.kin (M.D k)=cut M.kin
      (M.shifted .x G b+M.shifted .y G b+M.shifted .z G b) := by
    have a := u.lower
    rw [M.force_eq,potential,map_add,map_add] at a
    simp only [shifted,map_add,map_neg,map_mul,map_sub] at a ⊢
    linear_combination a
  have rev {σ} (s : Fixes M.P σ) :
      cut M.kin (M.D (k-MvPolynomial.map σ k))=cut M.kin
        (M.shifted .x G b+M.shifted .y G b+M.shifted .z G b-
        (MvPolynomial.map σ (M.shifted .x G b)+MvPolynomial.map σ (M.shifted .y G b)+
         MvPolynomial.map σ (M.shifted .z G b))) := by
    have l := congrArg (cutEndo (M.kinetic_rigid σ s)) w
    rw [cutEndo_at,cutEndo_at,map_add (MvPolynomial.map σ),map_add (MvPolynomial.map σ)] at l
    rw [M.law.sub,←s.diff M.free M.dc,map_sub,w,l,map_sub]
  cases e with
  | x =>
    obtain ⟨σ,s,_,a,y,z⟩ := sign_change f j (x:= -M.P.a) (y:=M.P.b) (z:=M.P.c)
      (by ring) rfl rfl
    refine ⟨_,(rev s).trans ?_⟩
    rw [M.shifted_odd (e:=.x) hg hb s a,M.shifted_fixed (e:=.y) hg hb s y,
      M.shifted_fixed (e:=.z) hg hb s z]
    congr 1
    ring
  | y =>
    obtain ⟨σ,s,_,a,y,z⟩ := sign_change f j (x:= M.P.a) (y:= -M.P.b) (z:=M.P.c)
      rfl (by ring) rfl
    refine ⟨_,(rev s).trans ?_⟩
    rw [M.shifted_fixed (e:=.x) hg hb s a,M.shifted_odd (e:=.y) hg hb s y,
      M.shifted_fixed (e:=.z) hg hb s z]
    congr 1
    ring
  | z =>
    obtain ⟨σ,s,_,a,y,z⟩ := sign_change f j (x:= M.P.a) (y:=M.P.b) (z:= -M.P.c)
      rfl rfl (by ring)
    refine ⟨_,(rev s).trans ?_⟩
    rw [M.shifted_fixed (e:=.x) hg hb s a,M.shifted_fixed (e:=.y) hg hb s y,
      M.shifted_odd (e:=.z) hg hb s z]
    congr 1
    ring

omit [CharZero K] in
lemma shifted_eq (e) : M.shifted e G b=
    C (M.strength e)*(M.W e G-(M.q e ⋆₃ M.q e)*b) := by
  have c : M.strength e*(M.rho e*M.rho e)=M.pot e := by
    have z := M.rho_nz e
    unfold strength pot
    field_simp
  rw [shifted,F,←M.length,←c,map_mul,map_mul]
  ring

lemma on_pulse (hg : G∈M.H.L) (nz : M.kin≠0) (u : M.PairLaws G b k) (e : Edge) :
    ∃ p, M.OnPulse e (M.W e G-(M.q e ⋆₃ M.q e)*b) p := by
  obtain ⟨t,v⟩ := M.cone_odd hg (u.rigid nz hg) u e
  refine ⟨C (2*M.κ e)⁻¹*(C (M.rho e)*t),?_⟩
  have c : (2*M.κ e)⁻¹∈M.P.base :=
    base_inverse M.H (M.P.base.mul_mem
      (by rw [←M.H.base];exact ⟨2,map_ofNat _ _⟩) (M.coupling e))
  have k : (2*M.κ e)⁻¹*(M.rho e)^3*2*M.strength e=1 := by
    have a := M.active e
    have l := M.rho_nz e
    unfold strength
    field_simp
  have y := congrArg ((cut M.kin).comp C) k
  simp only [RingHom.comp_apply,map_mul,map_pow,map_one,map_ofNat] at y
  rw [M.shifted_eq,←M.length] at v
  unfold OnPulse
  rw [prodD M.law,prodD M.law,M.dc _ c,←M.length,←M.rho_rate]
  simp only [map_sub,map_mul,map_add,map_zero,v]
  simp only [map_ofNat]
  linear_combination (cut M.kin (M.W e G)-cut M.kin (C (M.rho e))^2*cut M.kin b)*y

#print axioms on_pulse
end
end Three.System
