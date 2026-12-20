import StretchCore

/-! Along one orbit the direction of each active axis is fixed. Zeroes of any component at other times cause no difficulty. -/
namespace Three.Stretch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot} {t : Edge} {j : Bool}


open Trace

lemma ratio {q u : V ℝ} (a : q ×₃ u=0) (i l : Fin 3) :
    q i*u l=u i*q l := by
  by_cases b : q=0
  · rw [b,Pi.zero_apply,Pi.zero_apply,zero_mul,mul_zero]
  obtain ⟨t,rfl⟩ := Symmetry.Gram.Coordinates.proportional a (norm_positive b).ne'
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

lemma Axes.hold (b : Axes t S) (v : ∀ x∈S, m.Valid x) (s : r∈S)
    (k : equationsOf S=Trace.ideal m r) {i : Fin 3}
    (u : Axial.axis t j r.1.pair i≠0) (l : Fin 3) :
    let w := Axial.axis t j r.1.pair
    let q := Axial.axis t j position
    sc (w i)*q l-sc (w l)*q i∈equationsOf S := by
  intro w q
  have y (x) (z : x∈S) (a) : observe (relative x) (q a)=Axial.axis t j x.1.pair a :=
    congrFun ((hom _ _ _ _).trans (by rw [read_q (v x z)])) a
  have d : m.derivative ∘ q=Axial.axis t j velocity := by
    rw [show q=Axial.axis t j position from rfl,diff m.law,
      show m.derivative ∘ position=velocity from funext m.Dq]
  have z (x) (e : x∈S) (a) :
      observe (relative x) (m.derivative (q a))=Axial.axis t j x.2.pair a := by
    rw [show m.derivative (q a)=Axial.axis t j velocity a from congrFun d a]
    exact congrFun ((hom _ _ _ _).trans (by rw [read_v (v x e)])) a
  rw [k]
  apply transport sc m.law (RingHom.ker_isPrime _) (a:=q i) (b:=m.derivative (q i))
  · rw [RingHom.mem_ker,y r s];exact u
  · rw [RingHom.mem_ker,map_sub,map_mul,map_mul,read_scalar (v r s),read_scalar (v r s),
      y _ s,y _ s]
    dsimp [w];ring
  change _ ∈ Trace.ideal m r
  rw [←k]
  rintro _ ⟨x,e,rfl⟩
  rw [m.law.sub,prodD m.law,prodD m.law,m.dsc,m.dsc]
  simp only [map_sub,map_mul,map_add,map_zero,read_scalar (v x e),y x e,z x e]
  linear_combination w i*ratio (b.held x e j) i l

end
end Three.Stretch
