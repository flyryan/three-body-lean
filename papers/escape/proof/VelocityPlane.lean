import VelocityLaw

/-! A determinant that cannot vanish identically when all
positions are free. No permanent exclusion of crossings is needed. -/
namespace Three.ZPlane.Body
noncomputable section
open UV
variable {K : Type*} [Field K] (P : Body K)

def torque := P.x*P.fr-P.r*P.fx
def wedge : UV K := c P.r*U-c P.x*UV.V
def pairing : UV K := c P.y*U+c P.d*UV.V

lemma torque_eq : P.torque=tri fun i => -P.Jξ i*P.attract i := by
  unfold torque fx fr tri Jξ
  ring

variable {P} {S : Subring K} {D : UV K → UV K}

theorem Model.torque_ne [CharZero K] (M : P.Model S) : P.torque≠0 := by
  obtain ⟨D,h,r⟩ := M.shift 0 0 (P.a 0) (P.b 0)
  have a := h.linear r h.law.zero h.law.zero (h.da 0) (h.db 0)
  have s := (h.cuts M.good).seven
  obtain ⟨σ,f,z⟩ := (M.generated a).sign a.field s 0
  have x := f _ a.x
  have u := f _ a.r
  have l (i) := f _ (a.sub (M.a i))
  have t (i) := f _ (a.sub (M.b i))
  have m (i) := f _ (a.sub (M.k i))
  have j (i) : σ (P.Jξ i)=P.Jξ i := by simp only [Jξ,map_sub,map_mul,l,t,x,u]
  have b (i) : σ (P.attract i)=if i=0 then -P.attract i else P.attract i := by
    simp only [attract,map_div₀,map_mul,m,map_pow,z,ξ,map_add,l,t,x,u]
    by_cases e : i=0
    · simp [e,show (-P.ρ 0)^3= -(P.ρ 0)^3 by ring,div_neg]
    · rw [ite_eq_right (Ne.symm e),ite_eq_right e]
  intro y
  rw [torque_eq,tri] at y
  have v := congrArg σ y
  simp only [map_add,map_mul,map_neg,j,b,map_zero] at v
  norm_num at v
  have g := M.good
  apply mul_ne_zero (show (2:K)≠0 by norm_num)
    (mul_ne_zero (g.jx 0) (show P.attract 0≠0 from
      div_ne_zero (mul_ne_zero (g.nk 0) (g.nx 0)) (pow_ne_zero _ (g.nr 0))))
  linear_combination v-y

/-- Newton's derivative multiplied by the determinant. -/
structure Scaled (P : Body K) (S : Subring K) (D : UV K → UV K) : Prop where
  law : Law D
  base : ∀ a∈S, D (c a)=0
  dx : D (c P.x)=P.wedge*U
  dr : D (c P.r)=P.wedge*UV.V
  dy : D (c P.y)=c P.r*c P.speed-UV.V*P.pairing
  dd : D (c P.d)=U*P.pairing-c P.x*c P.speed
  du : D U= -P.wedge*c P.fx
  dv : D UV.V= -P.wedge*c P.fr

lemma Model.scaled (M : P.Model S) : ∃ D, P.Scaled S D := by
  obtain ⟨D,d,a,x,r,y,b,u,v⟩ := M.motion (P.wedge*U) (P.wedge*UV.V)
    (c P.r*c P.speed-UV.V*P.pairing) (U*P.pairing-c P.x*c P.speed)
    (-P.wedge*c P.fx) (-P.wedge*c P.fr)
  exact ⟨D,d,a,x,r,y,b,u,v⟩

lemma Scaled.deriv_wedge (d : P.Scaled S D) : D P.wedge=P.wedge*c P.torque := by
  rw [wedge,d.law.sub,prodD d.law,prodD d.law,d.dr,d.dx,d.du,d.dv,torque]
  simp only [wedge,map_mul,map_sub]
  ring

end
end Three.ZPlane.Body
