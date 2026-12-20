import SpinChartBinary

/-! Regular initial coordinates and normalized Newtonian potentials. -/
namespace Three.Charted
noncomputable section
open ZPlane ZPlane.Body ZPlane.UV LogPole
variable {K L : Type*} [Field K] [Field L] {ι : K →+* L}
  {a b d t x y : L} {u e v : K} {S : Subring L} {p : UV K} {P : Body K}
variable {F : Type*} [Field F] {g : UV L →+* F} {D : UV K → UV K} {δ : F → F}
variable {B : Subring K} {w : K} {s z : L}


structure Position (P : Body K) (B : Subring K) (ι : K →+* L)
    (S : Subring L) (s : L) : Prop where
  regular : s∈S
  sn : s≠0
  constants : ∀ x∈B, ι x∈S
  cols : ∀ i, s*ι (P.cols i)∈S

def invR (s b : L) (ι : K →+* L) (P : Body K) (i : Fin 3) :=
  b^2/(s*ι (P.ρ i))

lemma scale_potential (x y s b : L) (n : s≠0) :
    b^2*(x/y)=s*x*(b^2/(s*y)) := by
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  linear_combination -(x*b^2*y⁻¹)*(mul_inv_cancel₀ n)

lemma scale_force (x y v s b a z : L) (n : s≠0) (k : a*s^2=z*b^6) :
    a*(x*v/y^3)=z*x*(s*v)*(b^2/(s*y))^3 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 n)
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv,←inv_pow]
  have m : s^3*(s⁻¹)^3=1 := by rw [←mul_pow,mul_inv_cancel₀ n,one_pow]
  linear_combination x*v*(y⁻¹)^3*k-z*x*v*b^6*(y⁻¹)^3*m

lemma Position.xi (h : Position P B ι S s) (M : P.Constants B) (i : Fin 3) :
    s*ι (P.ξ i)∈S := by
  have x : s*ι P.x∈S := h.cols 0
  have r : s*ι P.r∈S := h.cols 1
  rw [ξ,map_add,map_mul,map_mul,mul_add,mul_left_comm s (ι _),mul_left_comm s (ι (P.b _))]
  exact S.add_mem (S.mul_mem (h.constants _ (M.a i)) x)
    (S.mul_mem (h.constants _ (M.b i)) r)

lemma Position.energy (h : Position P B ι S s) (M : P.Constants B)
    (n : b∈S) (k : ∀ i, invR s b ι P i∈S) : b^2*ι P.speed∈S := by
  have m (i) : b^2*ι (P.κ i/P.ρ i)∈S := by
    rw [map_div₀,scale_potential _ _ s b h.sn]
    exact S.mul_mem (S.mul_mem h.regular (h.constants _ (M.k i))) (k i)
  rw [speed,map_mul,map_ofNat,mul_left_comm]
  apply S.mul_mem (by rw [←one_add_one_eq_two];exact S.add_mem S.one_mem S.one_mem)
  simp only [potential,tri,map_add,mul_add]
  exact S.add_mem (S.mul_mem (S.pow_mem n 2) (h.constants _ M.h))
    (S.add_mem (S.add_mem (m 0) (m 1)) (m 2))

end
end Three.Charted
