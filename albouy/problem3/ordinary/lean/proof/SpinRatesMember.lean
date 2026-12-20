import SpinRatesTransport

/-! Every physical velocity respecting the two axes is attained, with a directed base when the base is the fixed axis. -/
namespace Three.SpinRates
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic _root_.Three.Dilation _root_.Three.Oval _root_.Three.Place MvPolynomial _root_.Three.SpinAxis _root_.Three.AxisRoom _root_.Three.SpinTurn _root_.Three.Stretch
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {i : Bool} {g : ℝ →+* E} {φ : Phase →+* E}
  {D Z : E → E} {x y w z o : V E} {Q U a b : Idx → E}
  {R T W : V ℝ} {q v : Point}


theorem member (w : Ruler.At m h ℓ S φ) (n : ∃ r∈S, area r≠0)
    (p : Pattern m t i ℓ S) (b : ℓ≠0) (c : m.algebraicOnEnergy h S)
    (flow : Dilation.Motion m (φ.comp sc) (φ ∘ position) (φ ∘ velocity)
      (φ ∘ (m.derivative ∘ velocity)) D Z)
    (s : r∈m.shell h ℓ) (a : Allowed t i ℓ S r.1.pair)
    (v : Aligned t i ℓ r.2.pair) : r∈S := by
  obtain ⟨K,H,L⟩ := destination w n p b s.1 flow a
  let X := axis t (!i) (φ ∘ position)
  let Y := axis t (!i) r.1.pair
  let A := rotor m t i ℓ
  let g := φ.comp sc
  have no : g ∘ ℓ≠0 := mapped_ne g b
  have r0 : A≠0 := rotor_ne m t i b
  have nz : g ∘ A≠0 := mapped_ne g r0
  have z := rotate w p
  have y := rotation s p.1.mass (still b ⟨a.1,v⟩)
  have nx : X≠0 := fun e => nz (by rw [show g ∘ A=X ×₃ _ from z.symm,e,zero_cross])
  have ny : Y≠0 := fun e => r0 (by rw [show A=Y ×₃ _ from y.symm,e,zero_cross])
  obtain ⟨α,β,W⟩ := split no (velocity_line w p) z nz
  obtain ⟨γ,δ,T⟩ := split b v.1 y r0
  have f : Fibre.Fixes φ Z := (Fibre.fixes_iff flow.vertical.law).mpr
    ⟨flow.vertical.fixed,fun j => congrFun flow.fixed j⟩
  have fix (l : V ℝ) : Z ∘ (g ∘ l)=0 := funext fun _ => flow.vertical.fixed _
  have fx : Z ∘ X=0 := by
    rw [show X=axis t (!i) (φ ∘ position) from rfl,Axial.diff flow.vertical.law,flow.fixed,zero_axis]
  have j := frame p.1.mass flow.vertical.law (fix ℓ) fx (fix A) no nx i g
  have go : K.vec (g ∘ ℓ) ℓ := K.refl ℓ
  have ga : K.vec (g ∘ A) A := K.refl A
  have gy : K.vec X Y := K.axis H t (!i)
  exact Offset.member w c s.1 s.2.1 H L flow.vertical.law f flow.active j W
    (K.slide t i go) (K.slide t (!i) gy) (K.slide t (!i) (carry K gy ga ny))
    (slide_nonzero t i b) T

end
end Three.SpinRates
