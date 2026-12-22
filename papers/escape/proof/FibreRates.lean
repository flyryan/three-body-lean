import FibreSpatial

namespace Three.RealPhase.Fibre
noncomputable section
variable {E : Type} [Field E] [CharZero E] {g : Mix E} {A : Axes E} {m : Data}
  {φ : Phase →+* E} {h : ℝ} {F : E → E}

structure Readout (m : Data) (h : ℝ) (φ : Phase →+* E) (F : E → E)
    (A : Axes E) (g : Mix E) : Prop extends Orbit m h φ F, g.Fits m (scalar φ),
      Aligned A (first φ) (second φ)

namespace Readout
variable (r : Readout m h φ F A g)
include r

omit [CharZero E] in
lemma moves :
    F ∘ g.L (first φ)=g.L (speed₁ φ) ∧
    F ∘ g.R (first φ) (second φ)=g.R (speed₁ φ) (speed₂ φ) := by
  have t := (r.constant r.real).differentiate r.law (first φ) (second φ)
  rwa [r.first',r.second'] at t

lemma frame : A.Fixed F := r.toOrbit.fixed r.toAligned

lemma dx : F (g.site A m h φ).x=A.plus (g.L (speed₁ φ)) := by
  simp only [Mix.site];rw [r.frame.dplus r.law,r.moves.1]
lemma dr : F (g.site A m h φ).r=A.plus (g.R (speed₁ φ) (speed₂ φ)) := by
  simp only [Mix.site];rw [r.frame.dplus r.law,r.moves.2]
lemma dy : F (g.site A m h φ).y=A.minus (g.L (speed₁ φ)) := by
  simp only [Mix.site];rw [r.frame.dminus r.law,r.moves.1]
lemma dd : F (g.site A m h φ).d=A.minus (g.R (speed₁ φ) (speed₂ φ)) := by
  simp only [Mix.site];rw [r.frame.dminus r.law,r.moves.2]

theorem velocities (Z : E → E) (z : Law Z) (s : Fixes φ Z) :
    (∀ i, Z (φ (velocity i))=0) ↔
      Z (F (g.site A m h φ).x)=0 ∧ Z (F (g.site A m h φ).r)=0 ∧
      Z (F (g.site A m h φ).y)=0 ∧ Z (F (g.site A m h φ).d)=0 := by
  obtain ⟨t,x,y⟩ := (fixes_pair z).mp s
  have a := r.toAligned.fixed z (by rw [x,dot_zero]) (by rw [y,dot_zero])
  have b := r.speeds r.toAligned
  rw [velocity_pair,r.dx,r.dr,r.dy,r.dd, (r.constant t).pair a z b.1 b.2]

omit [CharZero E] in
lemma momentum :
    g.L (speed₁ φ)=g.a • (φ ∘ m.P₁)+g.c • (φ ∘ m.P₂) ∧
    g.R (speed₁ φ) (speed₂ φ)=g.b • (φ ∘ m.P₂) := by
  apply g.undo
  · rw [speed₁,m.ve_one,map_subv,smap,smap,smul_add,smul_smul,smul_smul,r.aa,r.ac,
      neg_smul,sub_eq_add_neg];rfl
  · rw [speed₂,m.ve_two,map_subv,smap,smap,smul_add,smul_smul,smul_smul,smul_smul,
      mul_comm g.c g.a,r.ac,neg_smul,add_assoc,←add_smul,r.cc,add_comm,sub_eq_add_neg];rfl

end Readout
end
end Three.RealPhase.Fibre
