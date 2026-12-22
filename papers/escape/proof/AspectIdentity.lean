import AspectSeparate

/-! Algebraic elimination over arbitrary constants of the derivations, without a descent hypothesis. -/
namespace Three.Aspect
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque
variable {E : Type} [Field E] {g : ℝ →+* E} {D : E → E}
  {z w a b s t x y : E} {K : Subring E}
open _root_.Three.Stretch


lemma subtract (f : Joint K z w a b) (j : Joint K z w s t) :
    Joint K z w (a-s) (b-t) := by
  obtain ⟨p,i,k⟩ := f
  obtain ⟨q,l,m⟩ := j
  exact ⟨p-q,by rw [Polynomial.eval₂_sub,i,l],by rw [Polynomial.eval₂_sub,k,m]⟩

lemma power (j : Joint K z w a b) (n : ℕ) : Joint K z w (a^n) (b^n) := by
  obtain ⟨p,i,k⟩ := j
  exact ⟨p^n,by rw [Polynomial.eval₂_pow,i],by rw [Polynomial.eval₂_pow,k]⟩

def Substitutes (g : ℝ →+* E) (P : E → E → E) :=
  ∀ {D}, (d : Delta g D) → ∀ {z w x y s t},
    Joint d.law.ker z w x s → Joint d.law.ker z w y t →
    Joint d.law.ker z w (P x y) (P s t)

lemma specialize [CharZero E] {P : E → E → E} (p : Substitutes g P)
    (j : Vary g y x) (l : P x y=0) : ∀ t, P x t=0 := by
  obtain ⟨D,d,u,k⟩ := j
  intro t
  exact Joint.special d.law u
    (p d (Joint.const (a:=x) k) (Joint.pair (w:=t))) l

theorem identity [CharZero E] {P : E → E → E} (p : Substitutes g P)
    (h : Vary g x y) (j : Vary g y x) (l : P x y=0)
    (v : Umbilic.Rigid g t) : ∀ s, P s t=0 := by
  obtain ⟨D,d,u,_⟩ := h
  intro s
  exact Joint.special d.law u (p d (Joint.pair (w:=s))
    (Joint.const (a:=t) (v _ d))) (specialize p j l t)

end
end Three.Aspect
