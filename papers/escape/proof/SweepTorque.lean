import SweepFlat

/-! Within a plane, removing the remaining scalar angular equation
and the energy equation contributes two more strict inclusions. -/
namespace Three.RealPhase.Data.Flat
noncomputable section
open Symmetry Three.RealPhase.Data.Frame Restriction
variable (m : Data) (n : V ℝ) {P : Ideal Phase} {h : ℝ} {ℓ : V ℝ}

def pivot := (sc ∘ n) ×₃ Xcol
lemma fixed_position (x y : V Phase) (e) : m.impulse x y (dot n (edgeP e))=0 :=
  dot_fixed _ _ _ _
lemma axial (x : V Phase) :
    m.impulse x 0 (dot n (edgeV .x))=m.c11*dot n x ∧
    m.impulse x 0 (dot n (edgeV .y))= -(m.c12*dot n x) := by
  have g : m.impulse x 0 ∘ (sc ∘ n)=0 := funext fun _ => m.impulse_const _ _ _
  constructor
  · rw [dot,dif_dot (m.impulse_law _ _),g,zero_dot,zero_add,m.impulse_ve1,smul_zero,
      sub_zero,dot_mul];rfl
  · rw [dot,dif_dot (m.impulse_law _ _),g,zero_dot,zero_add,m.impulse_ve2,smul_zero,
      dot_sub,dot_zero,dot_mul,zero_sub];rfl

lemma angle (ℓ : V ℝ) :
    m.impulse (pivot n) 0 (m.errL ℓ ⋆₃ (sc ∘ n))=
      (Xcol ⋆₃ Xcol)*((sc ∘ n) ⋆₃ (sc ∘ n))-dot n Xcol*dot n Xcol := by
  have g : m.impulse (pivot n) 0 ∘ (sc ∘ n)=0 := funext fun _ => m.impulse_const _ _ _
  rw [dif_dot (m.impulse_law _ _),m.jShift,g,dot_zero,cross_zero,add_zero,add_zero,
    pivot,double_cross,sub_dot,mul_dot,mul_dot,dot_comm Xcol (sc ∘ n)]
  rfl

variable {n}
lemma rank5 (p : P.IsPrime) (v : n≠0) (a : dot n Xcol∈P) (b : dot n Ycol∈P)
    (c : dot n (edgeV .x)∈P) (e : dot n (edgeV .y)∈P) (k : ∀ i, m.errL ℓ i∈P) :
    5≤P.height := by
  have z : m.impulse (pivot n) 0 (m.errL ℓ ⋆₃ (sc ∘ n))∉P := by
    rw [angle]
    intro g
    apply p.mul_notMem (x_sq_out p) (out p v)
    simpa using P.add_mem g (P.mul_mem_left (dot n Xcol) a)
  have l : dot n (pivot n)=0 := by rw [dot,pivot,dot_comm,cross_dot_l]
  rw [show (5:ℕ∞)=4+1 by norm_num]
  apply gain (m.impulse_law (pivot n) 0) p (dot_mem_col k _) z
  intro q _
  apply rank4 m q v (core_fixed _ (fixed_position _ _ _ _ _) a)
    (core_fixed _ (fixed_position _ _ _ _ _) b)
  · exact core_fixed _ (by rw [(axial m n _).1,l,mul_zero]) c
  · exact core_fixed _ (by rw [(axial m n _).2,l,mul_zero,neg_zero]) e

lemma rank6 (p : P.IsPrime) (v : n≠0) (a : dot n Xcol∈P) (b : dot n Ycol∈P)
    (c : dot n (edgeV .x)∈P) (e : dot n (edgeV .y)∈P) (j : m.joint h ℓ≤P) :
    6≤P.height := by
  obtain ⟨w,k⟩ := joint_le.mp j
  let d := m.impulse_law Xcol 0
  have q := core_prime sc d p
  have r := Line.energy_drop m p w
  rw [show (6:ℕ∞)=5+1 by norm_num]
  apply le_trans _ (Ideal.height_add_one_le_of_lt_of_isPrime r)
  apply add_le_add_left
  apply rank5 m (ℓ:=ℓ) q v (core_fixed d (fixed_position _ _ _ _ _) a)
    (core_fixed d (fixed_position _ _ _ _ _) b)
  · apply core_once d c
    · rw [(axial m n Xcol).1];exact P.mul_mem_left _ a
    rw [(axial m n Xcol).1,prodD d,c11,m.impulse_const,Xcol,fixed_position]
    simp
  · apply core_once d e
    · rw [(axial m n Xcol).2];exact P.neg_mem (P.mul_mem_left _ a)
    rw [(axial m n Xcol).2,d.neg,prodD d,c12,m.impulse_const,Xcol,fixed_position]
    simp
  intro i
  exact core_fixed d (by rw [m.basis_imp,cross_self,cross_zero,zero_add];rfl) (k i)

end
end Three.RealPhase.Data.Flat
