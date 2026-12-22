import FiberLine

/-! The energy cannot be constant on a nonnull velocity line. This
also excludes the product residual, since a unit of E[t] is constant. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial

variable {E : Type} [Field E] {m : Data} {c : ℝ} {P : Ideal Phase}

def pencil (s d a b f g : E) (x y : V E) :=
  s*(x ⋆₃ (d • (a • x+b • y))+y ⋆₃ (d • (b • x+f • y)))-g

lemma curvature (s d a b f g : E) (x y w : V E) :
    pencil s d a b f g (x+(1:E) • w) y+pencil s d a b f g (x+(-1:E) • w) y-
      2*pencil s d a b f g (x+(0:E) • w) y=
      2*s*d*a*(w ⋆₃ w) := by
  simp only [pencil,dot_mul,mul_dot,dot_add,add_dot]
  ring

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1000000 in
lemma on_ray (m : Data) (φ : Phase →+* E) (w : V E) (t : E) :
    probe φ w t m.H=pencil
      (φ (C (line (2:ℝ)⁻¹))) (φ (C (line m.det⁻¹)))
      (φ (C (line (m.m₂⁻¹+m.m₃⁻¹)))) (φ (C (line m.m₂⁻¹)))
      (φ (C (line (m.m₁⁻¹+m.m₂⁻¹)))) (φ m.U)
      ((φ ∘ edgeV .x)+t • w) (φ ∘ edgeV .y) := by
  have x : probe φ w t ∘ edgeV .x=(φ ∘ edgeV .x)+t • w :=
    funext fun i => probe_X _ _ _ (.inl i)
  have y : probe φ w t ∘ edgeV .y=φ ∘ edgeV .y := by
    funext i
    change probe φ w t (X (.inr i))=φ (X (.inr i))
    rw [probe_X]
    simp [pack]
  simp only [H,T,map_sub,map_mul,map_add,map_dot,P₁,P₂,smap,map_addv,
    probe_C,x,y,U,pencil]

lemma varying [CharZero E] (m : Data) (φ : Phase →+* E) {w : V E} (n : w ⋆₃ w≠0)
    (r : E) : ray φ w m.H≠Polynomial.C r := by
  intro h
  have t (u : E) : probe φ w u m.H=r := by
    change Polynomial.eval u (ray φ w m.H)=r
    rw [h,Polynomial.eval_C]
  have k : probe φ w 1 m.H+probe φ w (-1) m.H-2*probe φ w 0 m.H=0 := by
    rw [t,t,t];ring
  rw [on_ray,on_ray,on_ray,curvature] at k
  have y (u : ℝ) (p : 0<u) : φ (C (line u))≠0 :=
    ((map_ne_zero_iff (φ.comp sc) (φ.comp sc).injective).mpr p.ne')
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (y _ (by norm_num))) (y _ (inv_pos.mpr m.det_pos)))
    (y _ (add_pos (inv_pos.mpr m.h₂) (inv_pos.mpr m.h₃)))) n) k

lemma forbid_line [CharZero E] (m : Data) (φ : Phase →+* E) {w : V E}
    (n : w ⋆₃ w≠0) (c : ℝ) : ray φ w (m.residual c)≠0 := by
  intro z
  by_cases h : c=0
  · rw [residual,ite_eq_left h] at z
    exact m.varying φ n 0 (z.trans (map_zero Polynomial.C).symm)
  rw [residual,ite_eq_right h,map_sub,map_mul,sub_eq_zero] at z
  have y : φ (sc c)≠0 := (map_ne_zero_iff (φ.comp sc) (φ.comp sc).injective).mpr h
  have k : IsUnit (ray φ w (sc c)) := by
    change IsUnit (ray φ w (C (line c)))
    rw [ray_C,Polynomial.isUnit_C]
    exact isUnit_iff_ne_zero.mpr y
  obtain ⟨r,_,e⟩ := Polynomial.isUnit_iff.mp (isUnit_of_dvd_unit ⟨_,z.symm⟩ k :
      IsUnit (ray φ w m.H))
  exact m.varying φ n r e.symm

theorem Remaining.horizontal (v : m.Remaining c P) : Horizontal P := by
  by_contra nh
  have p := v.prime
  let B := Phase ⧸ P
  let E := FractionRing B
  let i := algebraMap B E
  let φ := i.comp (Ideal.Quotient.mk P)
  have inj : Function.Injective i := IsFractionRing.injective B E
  have ker (x) : φ x=0 ↔ x∈P := by
    rw [show φ x=i (Ideal.Quotient.mk P x) from rfl,map_eq_zero_iff i inj]
    exact Ideal.Quotient.eq_zero_iff_mem
  let : CharZero E := ⟨by
    intro r s e
    have g : (φ.comp sc) (r:ℝ)=(φ.comp sc) (s:ℝ) := by rw [map_natCast,map_natCast,e]
    exact Nat.cast_injective (R:=ℝ) ((φ.comp sc).injective g)⟩
  obtain ⟨b,t,nz⟩ := position_equation p v.stable nh
  obtain ⟨w,u,n⟩ := nonnull (fun j => φ (C (b (.inl j))))
  have e := ray_lin φ w b ((ker _).mpr t) u
  exact m.forbid_line φ n c (line_contains ker p v.height nh nz w e v.level)

#print axioms Remaining.horizontal
end
end Three.RealPhase.Data
