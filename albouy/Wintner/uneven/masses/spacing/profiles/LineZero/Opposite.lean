module

public import LineZero.Resonance

@[expose] public section
noncomputable section
namespace LineZero
open scoped Matrix Classical
open Four Beam LineGuard Strait
variable {m X Y Z : Label → ℝ} {u v t s l n k : ℝ}
open EqualStep LineBasis

private def rise (v h : ℝ) :=
  v⁻¹*h^3+(v⁻¹)^2*h^2+(v⁻¹)^3*h

private lemma rise_lt {a b : ℝ} (p : 0<v) (q : 0<a) (r : a<b) :
    rise v a<rise v b := by
  have d := inv_pos.mpr p
  exact add_lt_add (add_lt_add
    (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ r q.le (by decide : (3:ℕ)≠0)) d)
    (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ r q.le (by decide : (2:ℕ)≠0)) (sq_pos_of_pos d)))
    (mul_lt_mul_of_pos_left r (pow_pos d 3))

private lemma rise_eq (p : 0<v) {a : ℝ} (q : 0<v-a) :
    ((v-a)⁻¹)^3 - (v⁻¹)^3=a * rise v ((v-a)⁻¹) := by
  unfold rise
  field_simp
  ring


private def headPoint : Label → ℝ := ![0,-1,-1,-1]

private lemma left_force (s : 2<u) (r : u<v) :
    let f:=accel m (baseEdges (sites u v)) headPoint
    f 1=m 0*((2:ℝ)⁻¹)^3 ∧ f 2=m 0*(u⁻¹)^3 ∧ f 3=m 0*(v⁻¹)^3 := by
  have a : 0<u:=by linarith
  have b : 0<v:=by linarith
  norm_num [accel,sites,headPoint,Four.Label,Fin.sum_univ_four,baseEdges,abs_of_pos a,
    abs_of_pos b]

private lemma left_positive (p : 0<m 0) (s : 2<u) (r : u<v) :
    LineGuard.bend (sites u v) headPoint (gravity m (sites u v))>0 := by
  have a : 0<u:=by linarith
  have b : 0<v:=by linarith
  have d:=rise_lt (v:=2) (by norm_num) (inv_pos.mpr b) (inv_lt_inv₀ b a |>.mpr r)
  have i:=mul_lt_mul_of_pos_left d (mul_pos (mul_pos (sub_pos.mpr s)
    (sub_pos.mpr (lt_trans s r))) p)
  have h (y : ℝ) (w : 0<y) :
      ((2:ℝ)⁻¹)^3 - (y⁻¹)^3=(y-2)*rise 2 (y⁻¹) := by
    have t:=rise_eq (v:=2) (a:=2-y) (by norm_num) (by linarith)
    rw [show 2-(2-y)=y by ring] at t
    linear_combination -t
  obtain ⟨h₁,h₂,h₃⟩:=left_force (m:=m) s r
  unfold LineGuard.bend
  rw [bracket_eq]
  change 0<(2-0)*((-1-0)*_-(-1-0)*_)+(u-0)*((-1-0)*_-(-1-0)*_)+(v-0)*((-1-0)*_-(-1-0)*_)
  simp only [gravity,act,LinearMap.coe_mk,AddHom.coe_mk,h₁,h₂,h₃]
  linear_combination i-(v-2)*m 0*h u a+(u-2)*m 0*h v b

lemma interior (p : 0<m 0) (s : 2<u) (r : u<v) (h : Balanced m u v l) :
    0<LineGuard.bend (sites u v) (shape (u-2) (v-2)) (gravity m (sites u v)) := by
  have id : shape (u-2) (v-2)=sites u v+(2:ℝ) • headPoint := by
    funext i
    fin_cases i <;> norm_num [shape,sites,headPoint] <;> ring
  have z:=left_positive p s r
  unfold LineGuard.bend at z ⊢
  rw [id,map_add,map_smul,h.grav]
  simp only [bracket_add₂,bracket_scale₂,bracket_add₃,bracket_scale₃,bracket_same,swapped]
  linarith

end LineZero
