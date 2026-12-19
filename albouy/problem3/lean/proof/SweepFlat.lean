import SweepCollinear

/-! Four independent equations put positions and velocities in a
specified plane. Directional changes of positions are defined on
the full distance algebra using commutators. -/
namespace Three.RealPhase.Data.Flat
noncomputable section
open Symmetry Three.RealPhase.Data.Frame
variable (m : Data) (x y : V Phase) (n : V ℝ) {P : Ideal Phase}

def shift := derivVec (pack x y)
lemma shift_law : Law (shift x y) := deriv_law _
lemma first : shift x y ∘ edgeV .x=x := funext fun i => derivVec_X _ (Sum.inl i)
lemma second : shift x y ∘ edgeV .y=y := funext fun i => derivVec_X _ (Sum.inr i)
lemma position_fixed (e) : shift x y ∘ edgeP e=0 := funext fun _ => derivVec_C _ _
lemma scalar_fixed : shift x y ∘ (sc ∘ n)=0 := funext fun _ => derivVec_C _ _

def change := bracket (shift x y) m.derivative
lemma change_law : Law (change m x y) := law_bracket (shift_law x y) m.law
lemma change_side (e) : change m x y ∘ edgeP e=shift x y ∘ edgeV e := by
  rw [change,br_vec,m.dpos,position_fixed,dif_zero m.law,sub_zero]
lemma change_base : change m x y ∘ (sc ∘ n)=0 := by
  rw [change,br_vec,m.dvec,scalar_fixed,dif_zero (shift_law _ _),dif_zero m.law,sub_zero]

lemma dot_fixed (e) : shift x y (dot n (edgeP e))=0 := by
  rw [dot,dif_dot (shift_law _ _),scalar_fixed,position_fixed,zero_dot,dot_zero,add_zero]
lemma dot_change (e) : change m x y (dot n (edgeP e))=(sc ∘ n) ⋆₃ (shift x y ∘ edgeV e) := by
  rw [dot,dif_dot (change_law _ _ _),change_base,change_side,zero_dot,zero_add]

variable {n}
lemma out (p : P.IsPrime) (v : n≠0) : (sc ∘ n) ⋆₃ (sc ∘ n)∉P := by
  rw [←map_dot];exact scalar_out p (norm_positive v).ne'

include m
lemma rank2 (p : P.IsPrime) (v : n≠0) (a : dot n Xcol∈P) (b : dot n Ycol∈P) :
    2≤P.height := by
  let t := sc ∘ n
  rw [show (2:ℕ∞)=1+1 by norm_num]
  apply gain (change_law m 0 t) p b (by rw [Ycol,dot_change,second];exact out p v)
  intro q _
  have e := core_fixed (change_law m 0 t) (by rw [Xcol,dot_change,first,dot_zero] :
    change m 0 t (dot n Xcol)=0) a
  simpa using gain (change_law m t 0) q e (by
    rw [Xcol,dot_change,first];exact out q v) (n:=0) (fun _ _ => bot_le)

lemma rank4 (p : P.IsPrime) (v : n≠0) (a : dot n Xcol∈P) (b : dot n Ycol∈P)
    (c : dot n (edgeV .x)∈P) (e : dot n (edgeV .y)∈P) : 4≤P.height := by
  let t := sc ∘ n
  rw [show (4:ℕ∞)=2+1+1 by norm_num]
  apply gain (shift_law 0 t) p e (by
    rw [dot,dif_dot (shift_law _ _),scalar_fixed,second,zero_dot,zero_add]
    exact out p v)
  intro q _
  have g : shift 0 t (dot n (edgeV .x))=0 := by
    rw [dot,dif_dot (shift_law _ _),scalar_fixed,first,zero_dot,dot_zero,add_zero]
  apply gain (shift_law t 0) q (core_fixed _ g c) (by
    rw [dot,dif_dot (shift_law _ _),scalar_fixed,first,zero_dot,zero_add]
    exact out q v)
  intro r _
  exact rank2 m r v (core_fixed _ (dot_fixed _ _ _ _) (core_fixed _ (dot_fixed _ _ _ _) a))
    (core_fixed _ (dot_fixed _ _ _ _) (core_fixed _ (dot_fixed _ _ _ _) b))
end
end Three.RealPhase.Data.Flat
