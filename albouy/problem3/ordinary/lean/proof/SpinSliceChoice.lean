import IsotropyFinal

/-! Selecting the tangent rotation and proving its action on curvature and the normal. -/
namespace Three.SpinSlice
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E} {l h j w : V E} {V₁ V₂ : Idx → E} {N₀ α u : Idx → E} {τ ρ : E → E → E}


structure Rotation (m : Data) (g : ℝ →+* E) (Q N : Idx → E) (o : V E) (k : E) (T : E → E) : Prop where
  n : FullNormal.Normal m g Q N
  p : UnitAxis Q o
  dt : Delta g T
  tq : T ∘ Q=rotor o Q
  tn : T ∘ AxesPlane.within o N=rotor o (AxesPlane.within o N)
  tk : T k=0

lemma select (f : Slice.Shape m g Q N o t P B I x 0)
    (v : Motion m g Q U A F Z) (y : Mixed.Curvature m g Q U N k) :
    ∃ T, Rotation m g Q N o k T := by
  have b := f.form
  rw [zero_smul,sub_zero] at b
  by_cases p : P=0
  · obtain ⟨T,d,e⟩ := Slice.third f
    rw [zero_smul,add_zero,f.tq] at e
    have z := (SliceRates.radial f v y p).2.1
    rw [p,sub_zero] at b
    exact ⟨T,f.n,f.p,d,e,by rw [b,e],by rw [z,d.law.one]⟩
  obtain ⟨L,M,T,c,j,h⟩ := SliceRates.reduced f y p
  have e := (h.resolve_right (fun a => a.1 rfl)).2
  rw [e,mul_zero] at j
  have q : T ∘ Q=rotor o Q := by
    rw [←f.tq]
    funext i
    simp only [Function.comp_apply,j.tq,zero_mul,add_zero]
  refine ⟨T,f.n,f.p,j.dt,q,?_,?_⟩
  · have a : T ∘ P=rotor o P := by
      rw [turn_p f]
      funext i
      simp only [Function.comp_apply,j.tp,zero_add,zero_mul,zero_sub,neg_one_mul,Pi.neg_apply]
    rw [b,subV j.dt.law,q,a,AxesPlane.turn_sub]
  have a := (FrameLaw.left_pair j).1
  rw [j.dx.law.zero,mul_zero,zero_add,zero_mul,add_zero,j.dt.law.sub,j.dt.law.one,
    zero_sub,eq_comm] at a
  exact neg_eq_zero.mp ((mul_eq_zero.mp a).resolve_left (by have := Slice.positive f p; positivity))

end
end Three.SpinSlice
