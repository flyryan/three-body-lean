import ConeOdd

/-! Averaging the pulse equation over the three distance signs
can be done before taking the cone quotient. -/
namespace Three.System
noncomputable section
open MvPolynomial SquareClasses
variable {R K : Type} [Field R] [Field K] [CharZero K] {M : System R K}
    {W p : Poly K} {e : Edge}

lemma OnPulse.average {σ : K →+* K} (s : Fixes M.P σ) (f : Rigid M.P W)
    (h : M.OnPulse e W p) : M.OnPulse e (W+W) (p+MvPolynomial.map σ p) := by
  unfold OnPulse at *
  have w := congrArg (cutEndo (M.kinetic_rigid σ s)) h
  rw [cutEndo_at,cutEndo_at,map_sub (MvPolynomial.map σ),map_mul (MvPolynomial.map σ),
    map_mul (MvPolynomial.map σ),M.H.rigid (M.qs_add e) σ s,M.H.rigid (M.qv_add e) σ s,
    f σ s,s.diff M.free M.dc] at w
  rw [M.law.add,mul_add,mul_add,add_sub_add_comm,map_add,h,w,map_add]

theorem OnPulse.rational (rw' : Rigid M.P W) (h : M.OnPulse e W p) :
    ∃ t∈scaled M.H.L, M.OnPulse e W t := by
  have s := M.H.independent M.free M.dc
  obtain ⟨σ,hs,bs,sa,_,_⟩ := sign_change M.H.holds s (x:= -M.P.a) (y:=M.P.b) (z:=M.P.c)
    (by ring) rfl rfl
  obtain ⟨τ,ht,bt,ta,tb,_⟩ := sign_change M.H.holds s (x:= M.P.a) (y:= -M.P.b) (z:=M.P.c)
    rfl (by ring) rfl
  obtain ⟨ρ,hr,br,ra',rb,rc⟩ := sign_change M.H.holds s (x:= M.P.a) (y:=M.P.b) (z:= -M.P.c)
    rfl rfl (by ring)
  have m (j) := M.H.holds.all s (p.coeff j)
  unfold tower at m
  have m₂ := drop_sum (fix_root (fix_root br ra') rb) rc m
  have m₁ := drop_sum (fix_root bt ta) tb m₂
  have m₀ := drop_sum bs sa m₁
  have e₂ := h.average hr rw'
  have e₁ := e₂.average ht rw'.twice
  have e₀ := e₁.average hs rw'.twice.twice
  have he := coefficients_in (L:=scaled M.H.L)
    (fun i => into_scaled M.H.L (M.H.vel i)) (fun j => m₀ j)
  have c : (8:K)⁻¹ ∈ M.P.base := base_inverse M.H (by rw [←M.H.base];exact ⟨8,map_ofNat _ _⟩)
  refine ⟨_,(scaled M.H.L).mul_mem (into_scaled M.H.L (M.H.constant c)) he,?_⟩
  have inv : C ((8:K)⁻¹)*8=(1:Poly K) := by
    rw [←map_ofNat (C : K →+* Poly K) 8,←map_mul,inv_mul_cancel₀ (by norm_num : (8:K)≠0),map_one]
  unfold OnPulse at *
  rw [prodD M.law,M.dc _ c,zero_mul,zero_add]
  have v := congrArg (cut M.kin) inv
  simp only [map_sub,map_mul,map_add,map_one,map_ofNat] at v e₀ ⊢
  linear_combination cut M.kin (C ((8:K)⁻¹))*e₀+cut M.kin W*v

#print axioms OnPulse.rational
end
end Three.System
