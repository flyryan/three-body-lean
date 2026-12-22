import SliceRatesQuarter

/-! The physical frame satisfies the component identities. -/
namespace Three.SliceRates
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E}

variable (f : Slice.Shape m g Q N o t P B I x s)
include f

theorem axes (y : Mixed.Curvature m g Q U N k) (p : P≠0)
    (l : Delta g L) (e : L ∘ Q=P+x • Q) (m₀ : Delta g M) (a : M ∘ Q=B)
    (v : Delta g T) (q : T ∘ Q=t+s • Q) :
    ∃ z c, FrameLaw.Axes g Q t P B x (1-k) s c z (T s) L M T := by
  obtain ⟨xp,xx⟩ := first_derivative f y l e p
  obtain ⟨yp,yx⟩ := second_derivative f y m₀ a p
  obtain ⟨z,c,bz,bc,tp,tx⟩ := third_derivative f v q p
  have i := first_axis f l e
  have j := second_axis f m₀ a
  have h := third_axis f v q
  have b : Basic g Q (T ∘ Q) := by rw [q];exact third_base f
  exact ⟨z,c,l,m₀,v,bx f,(base g Q).sub_mem (base g Q).one_mem y.basic,bs f,bc,bz,
    FrameLaw.rate v b (bs f),pbase f,independent f p,xx,yx,tx,first_s f v q l tp e,
    second_s f v q m₀ tp a,rfl,fun i => congrFun e i,fun i => congrFun a i,fun i => congrFun q i,
    fun a => congrFun (x_turn f l i e) a,fun b => congrFun (y_turn f m₀ j a) b,
    fun a => congrFun (t_turn f v h q) a,fun a => congrFun xp a,fun a => congrFun yp a,
    fun a => congrFun tp a,first_b f l i xp,second_b f m₀ j yp,third_b f v h tp⟩

theorem reduced (y : Mixed.Curvature m g Q U N k) (p : P≠0) :
    ∃ L M T c, FrameLaw.Axes g Q t P B x (1-k) s c ((1-k)*s) ((1-k)*(c+s^2)) L M T ∧
      ((s=0 ∧ c=0) ∨ (s≠0 ∧ c=1)) := by
  obtain ⟨L,l,e⟩ := (Slice.first f).1
  obtain ⟨M,j,a⟩ := (Slice.second f).1
  obtain ⟨T,v,q⟩ := Slice.third f
  obtain ⟨z,c,w⟩ := axes f y p l e j a v q
  obtain ⟨h,r,b⟩ := FrameLaw.reduced w (Slice.positive f p)
  rw [h,r] at w
  exact ⟨L,M,T,c,w,b⟩

end
end Three.SliceRates
