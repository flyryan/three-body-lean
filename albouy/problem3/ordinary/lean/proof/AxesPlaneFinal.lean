import AxesPlaneVertical

/-! Projecting relative positions and velocities to the ordinary plane. -/
namespace Three.AxesPlane
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw
variable {E : Type} [Field E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E}


def within (o : V E) (X : Idx → E) := X-along o X

lemma within_flat (o : V E) (X : Idx → E) : Sphere.Flat o (within o X) := by
  have e : within o X=(-1:E) • rotor o (rotor o X) := by
    rw [within,along,neg_one_smul]
    abel
  rw [e]
  exact flat_scale (planar _ _) _

lemma within_pair (m : Data) (g : ℝ →+* E) (i : o ⋆₃ o=1)
    (p : Sphere.Flat o Y) (X : Idx → E) :
    Oval.weight m g (within o X) Y=Oval.weight m g X Y := by
  rw [within,minus,along_perp m g i p,sub_zero]

lemma within_rate (d : Delta g D) (i : D ∘ o=0) (X : Idx → E) :
    D ∘ within o X=within o (D ∘ X) := by
  rw [within,subV d.law,along_rate d i,within]

lemma turn_within (i : o ⋆₃ o=1) (X : Idx → E) : rotor o (within o X)=rotor o X := by
  rw [within,along,turn_sub,turn_add,turn_turn i (planar o X),add_neg_cancel,sub_zero]

lemma plusV (d : Law D) (X Y : Idx → E) : D ∘ (X+Y)=D ∘ X+D ∘ Y :=
  funext fun _ => d.add _ _

lemma timesV (d : Law D) (a : E) (X : Idx → E) :
    D ∘ (a • X)=D a • X+a • (D ∘ X) := funext fun _ => prodD d _ _

lemma negV (d : Law D) (X : Idx → E) : D ∘ (-X)= -(D ∘ X) := funext fun _ => d.neg _

lemma basic_sub (u : Basic g Q X) (v : Basic g Q Y) : Basic g Q (X-Y) := by
  intro D d f
  rw [subV d.law,u D d f,v D d f,sub_zero]

lemma basic_add (u : Basic g Q X) (v : Basic g Q Y) : Basic g Q (X+Y) := by
  intro D d f
  rw [plusV d.law,u D d f,v D d f,add_zero]

lemma basic_times (u : Basic g Q X) (v : a∈base g Q) : Basic g Q (a • X) := by
  intro D d f
  rw [timesV d.law,u D d f,v D d f,smul_zero,zero_smul,add_zero]

lemma basic_neg (u : Basic g Q X) : Basic g Q (-X) := by
  intro D d f
  rw [negV d.law,u D d f,neg_zero]

lemma basic_within (u : Basic g Q X) (p : Basic g Q o) : Basic g Q (within o X) := by
  intro D d f
  have z : rotor o 0=0 := by simpa only [zero_smul] using turn_scale o Q (0:E)
  rw [within_rate d (p D d f),u D d f,within,along,z,z,zero_add,sub_zero]

end
end Three.AxesPlane
