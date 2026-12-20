import PlaneRankMoves

/-! Prescribed infinitesimal changes in the common plane. -/
namespace Three.PlaneRank
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Frame RealPhase.Fibre SpinRead MvPolynomial
variable {E : Type} [Field E] [CharZero E] {m : Data} {h : ℝ} {ℓ : V ℝ}
  {φ : Phase →+* E} {S : Set Snapshot} {A : Fibre.Axes E}


def possible (φ : Phase →+* E) (x y : V E) :=
  ∃ Z : E → E, Law Z ∧ (∀ r, Z (scalar φ r)=0) ∧ Z ∘ first φ=x ∧ Z ∘ second φ=y

omit [CharZero E] in
lemma combine {x y u v : V E} (a b : E) (f : possible φ x y) (g : possible φ u v) :
    possible φ (a • x+b • u) (a • y+b • v) := by
  obtain ⟨D,d,q,rfl,rfl⟩ := f
  obtain ⟨F,z,r,rfl,rfl⟩ := g
  exact ⟨_,(d.scale a).plus (z.scale b),fun t => by rw [q,r,mul_zero,mul_zero,zero_add],rfl,rfl⟩

lemma variations (w : Ruler.At m h ℓ S φ) (p : (cartEquations S).IsPrime)
    (k : (positionEquations S).height≤2) (f : onePlane S) (a : ∃ r∈S, area r≠0)
    (s : Aligned A (first φ) (second φ)) : Varies A φ := by
  have i (u v r t) := Shear.step w (changes w.level p k f u v r t)
  have j : possible φ (first φ) 0 := by
    obtain ⟨D,d,g,x,y⟩ := i 1 0 0 0
    simp only [map_zero,map_one,zero_mul,one_mul,add_zero] at x y
    exact ⟨D,d,g,funext x,funext y⟩
  have l : possible φ (second φ) 0 := by
    obtain ⟨D,d,g,x,y⟩ := i 0 1 0 0
    simp only [map_zero,map_one,zero_mul,one_mul,zero_add,add_zero] at x y
    exact ⟨D,d,g,funext x,funext y⟩
  have m : possible φ 0 (first φ) := by
    obtain ⟨D,d,g,x,y⟩ := i 0 0 1 0
    simp only [map_zero,map_one,zero_mul,one_mul,add_zero] at x y
    exact ⟨D,d,g,funext x,funext y⟩
  have n : possible φ 0 (second φ) := by
    obtain ⟨D,d,g,x,y⟩ := i 0 0 0 1
    simp only [map_zero,map_one,zero_mul,one_mul,zero_add,add_zero] at x y
    exact ⟨D,d,g,funext x,funext y⟩
  intro x y u v
  obtain ⟨α,β,e⟩ := span (w:=x) (by rw [s.normal,mul_dot,u,mul_zero]) (gram w a)
  obtain ⟨γ,δ,q⟩ := span (w:=y) (by rw [s.normal,mul_dot,v,mul_zero]) (gram w a)
  rw [sub_sub] at e q
  have z := combine 1 1 (combine α β j l) (combine γ δ m n)
  simp only [smul_zero,one_smul,zero_add,add_zero,←sub_eq_zero.mp e,←sub_eq_zero.mp q] at z
  exact z

end
end Three.PlaneRank
