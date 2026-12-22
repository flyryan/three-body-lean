import SpinChartTermsForce

/-! The two regular force numerators for all three choices of divisor. -/
namespace Three.Charted
noncomputable section
open ZPlane ZPlane.Body ZPlane.UV LogPole
variable {K L : Type*} [Field K] [Field L] {ι : K →+* L}
  {a b d t x y : L} {u e v : K} {S : Subring L} {p : UV K} {P : Body K}
variable {F : Type*} [Field F] {g : UV L →+* F} {D : UV K → UV K} {δ : F → F}
variable {B : Subring K} {w : K} {s z : L}


lemma Position.edge (h : Position P B ι S s) (M : P.Constants B)
    (k : ∀ i, invR s b ι P i∈S) (j : y∈S) (e : a*s^2=y*b^6)
    {v : K} (l : v∈B) (i : Fin 3) : a*ι (v*P.attract i)∈S := by
  rw [map_mul,mul_left_comm,attract,map_div₀,map_mul,map_pow,scale_force _ _ _ s b a y h.sn e]
  exact S.mul_mem (h.constants _ l)
    (S.mul_mem (S.mul_mem (S.mul_mem j (h.constants _ (M.k i))) (h.xi M i))
    (S.pow_mem (k i) 3))

lemma Position.weights (h : Position P B ι S s) (M : P.Constants B)
    (m : b≠0) (l : b∈S) (n : z∈S) (v : d=z*b^2) (u : d=s*a)
    (k : ∀ i, invR s b ι P i∈S) (j : y∈S) (e : a*s^2=y*b^6) :
    Weights P B ι S s b d z a := by
  refine ⟨m,v,u,h.regular,l,n,h.constants,h.cols 0,h.cols 1,h.cols 2,h.cols 3,
    h.energy M l k,?_,?_⟩
  · simp only [fx,tri,map_add,mul_add]
    have r (i) := h.edge M k j e (M.a i) i
    exact S.add_mem (S.add_mem (r 0) (r 1)) (r 2)
  · simp only [fr,tri,map_add,mul_add]
    have r (i) := h.edge M k j e (M.b i) i
    exact S.add_mem (S.add_mem (r 0) (r 1)) (r 2)

end
end Three.Charted
