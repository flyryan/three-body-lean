import SliceNormal

/-! Position dependence of the moving frame. -/
namespace Three.Slice
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E}

variable (f : Shape m g Q N o t P B I x s)
include f

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma bI : I∈base g Q := f.size ▸ basic_weight m (Basic.self g Q) (Basic.self g Q)

lemma tbase : Basic g Q t := by
  rw [f.tq]
  exact f.p.spin_basic (Basic.self g Q)

lemma bs : s∈base g Q := by
  have u := (base g Q).div_mem ((base g Q).neg_mem (basic_weight m f.n.basic (tbase f))) (bI f)
  rw [nt f,neg_mul,neg_neg,mul_div_cancel_right₀ _ (pos f).ne'] at u
  exact u

lemma pbase : Basic g Q P := by
  have h : P=Q-s • t-within o N := by rw [f.form];abel
  rw [h]
  exact basic_sub (basic_sub (Basic.self g Q) (basic_times (tbase f) (bs f)))
    (basic_within f.n.basic (f.p.basic g))

lemma bbase : Basic g Q B := by
  rw [f.bp]
  exact basic_neg (f.p.spin_basic (pbase f))

lemma bx : x∈base g Q := by
  have u := (base g Q).div_mem (basic_weight m (pbase f) (pbase f)) (bI f)
  rw [f.pp,mul_div_cancel_right₀ _ (pos f).ne'] at u
  exact u

lemma first_base : Basic g Q (P+x • Q) :=
  basic_add (pbase f) (basic_times (Basic.self g Q) (bx f))

lemma third_base : Basic g Q (t+s • Q) :=
  basic_add (tbase f) (basic_times (Basic.self g Q) (bs f))

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma first_flat : Sphere.Flat o (P+x • Q) :=
  flat_add f.flat (flat_scale f.p.plane _)

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma third_flat : Sphere.Flat o (t+s • Q) :=
  flat_add (tflat f) (flat_scale f.p.plane _)

lemma first_axis (d : Delta g D) (i : D ∘ Q=P+x • Q) : D ∘ o=0 :=
  f.p.stationary d (by rw [i];exact first_flat f)

lemma second_axis (d : Delta g D) (i : D ∘ Q=B) : D ∘ o=0 :=
  f.p.stationary d (by rw [i];exact bflat f)

lemma third_axis (d : Delta g D) (i : D ∘ Q=t+s • Q) : D ∘ o=0 :=
  f.p.stationary d (by rw [i];exact third_flat f)

end
end Three.Slice
