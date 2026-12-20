import ProjectiveChain

/-! On the cone, any field displacement modulo scaling gives the same matrix differential. -/
namespace Three.Projective
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {F Z D : E → E}
open RealPhase.Fibre
open MvPolynomial


set_option maxHeartbeats 1100000 in
theorem transfer {a b c d : ℝ} {k : E} (w : Ruler.At m h ℓ S φ)
    (l : Delta (φ.comp sc) D)
    (e : D ∘ (φ ∘ position)=mix (φ ∘ position) (φ (sc a)) (φ (sc b)) (φ (sc c))
      (φ (sc d))-k • (φ ∘ position)) : Restriction.Holds (cone S) a b c d := by
  let X₀ : V R := (C a : R) • Xd+(C b : R) • Yd
  let Y₀ : V R := (C c : R) • Xd+(C d : R) • Yd
  let T := derivVec (pack X₀ Y₀)
  refine ⟨T,deriv_law _,derivVec_C _,?_,fun i => derivVec_X _ _,fun i => derivVec_X _ _⟩
  intro p r
  apply (samples w _).mpr
  intro t
  let ψ := sample φ t
  have y (x : ℝ) : ψ (C x)=φ (sc x) := eval₂Hom_C _ _ _
  have z (j : Idx) : D (ψ (X j))=ψ (T (X j))-k*ψ (X j) := by
    rw [show T (X j)=pack X₀ Y₀ j from derivVec_X _ _]
    rcases j with i|i
    · change D (ψ (X (.inl i)))=ψ ((C a:R)*Xd i+(C b:R)*Yd i)-k*ψ (X (.inl i))
      rw [map_add,map_mul,map_mul,y,y,Xd,Yd,left,right]
      simp only [ψ,sample,eval₂Hom_X']
      exact move (a:=a) (b:=b) (k:=k) l t (position (.inl i)) (position (.inl i))
        (position (.inr i)) (congrFun e (.inl i))
    change D (ψ (X (.inr i)))=ψ ((C c:R)*Xd i+(C d:R)*Yd i)-k*ψ (X (.inr i))
    rw [map_add,map_mul,map_mul,y,y,Xd,Yd,left,right]
    simp only [ψ,sample,eval₂Hom_X']
    exact move (a:=c) (b:=d) (k:=k) l t (position (.inr i)) (position (.inl i))
      (position (.inr i)) (congrFun e (.inr i))
  have i := chain l.law (fun x => by rw [y]; exact l.fixed x)
    (deriv_law _) (derivVec_C _) z p
  rw [show ψ p=0 from (samples w p).mp r t, l.law.zero,
    show ψ (derivVec X p)=0 from (samples w _).mp (radial r) t,mul_zero,sub_zero] at i
  exact i.symm

end
end Three.Projective
