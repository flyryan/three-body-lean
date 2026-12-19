import RulerEnergy

/-! Centered angular momentum in the three unscaled relative differences. The coefficients are positive for every mass triple. -/
namespace Three.Ruler
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {D Z : E → E}


section
variable {A F : Type} [CommRing A] [CommRing F]

def rot (a b c : A) (q u : Idx → A) :=
  a • (x q ×₃ x u)+b • (y q ×₃ y u)+c • ((x q+y q) ×₃ (x u+y u))

lemma map_rot (f : A →+* F) (a b c : A) (q u : Idx → A) :
    f ∘ rot a b c q u=rot (f a) (f b) (f c) (f ∘ q) (f ∘ u) := by
  simp only [rot,smap,map_addv,map_cross]
  rfl

lemma dif_rot {T : A → A} (d : Law T)
    {a b c : A} (v : T a=0) (z : T b=0) (k : T c=0)
    {q u : Idx → A} (e : T ∘ q=0) :
    T ∘ rot a b c q u=rot a b c q (T ∘ u) := by
  have sx : T ∘ x q=0 := funext fun i => congrFun e (Sum.inl i)
  have sy : T ∘ y q=0 := funext fun i => congrFun e (Sum.inr i)
  simp only [rot,dif_add d,dif_const_smul d v,dif_const_smul d z,dif_const_smul d k,
    dif_cross d,sx,sy,add_zero,zero_cross,zero_add]
  rfl

lemma scaled (a b c t : A) {q u : Idx → A} (p : y q=t • x q) (n : y u=t • x u) :
    rot a b c q u=(a+b*t^2+c*(1+t)^2) • (x q ×₃ x u) := by
  rw [rot,p,n,show x q+t • x q=(1+t) • x q by rw [add_smul,one_smul],
    show x u+t • x u=(1+t) • x u by rw [add_smul,one_smul]]
  simp only [scaled_cross,cross_scaled,smul_smul,←add_smul]
  congr 1
  ring

lemma vanish (a b c t : A) {q u : Idx → A} (p : y q=t • x q)
    (n : x q ×₃ x u=0) (b' : x q ×₃ y u=0) : rot a b c q u=0 := by
  simp only [rot,p,sum_cross,cross_sum,scaled_cross,n,b',smul_zero,add_zero]
end

end
end Three.Ruler
