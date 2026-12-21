module

public import LineBasis.Norm

@[expose] public section
noncomputable section
namespace LineBasis
open scoped Matrix Classical
open Four LineJet Beam
open LineGuard EqualStep


variable {m : Label→ℝ} {u v l a β δ t p g : ℝ}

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

private lemma tip_force (s : 2<u) (r : u<v) :
    let f:=accel m (baseEdges (sites u v)) (shape 0 1)
    f 0=m 3*(v⁻¹)^3 ∧ f 1=m 3*((v-2)⁻¹)^3 ∧ f 2=m 3*((v-u)⁻¹)^3 := by
  have a : 0<v:=by linarith
  have b : 0<v-2:=by linarith
  have c : 0<v-u:=by linarith
  simp [accel,sites,shape,Four.Label,Fin.sum_univ_four,baseEdges,abs_of_pos a,abs_of_pos b,
    abs_of_pos c]

lemma tip_negative (p : 0<m 3) (s : 2<u) (r : u<v) :
    bend (sites u v) (shape 0 1) (gravity m (sites u v))<0 := by
  have a : 0<v:=by linarith
  have b : 0<v-2:=by linarith
  have c : 0<v-u:=by linarith
  have i : (v-2)⁻¹<(v-u)⁻¹ := inv_lt_inv₀ b c |>.mpr (by linarith)
  have d:=rise_lt a (inv_pos.mpr b) i
  have j:=mul_lt_mul_of_pos_left d (show 0<2*u*m 3 by
    have hu : 0<u:=by linarith
    positivity)
  obtain ⟨h₀,h₁,h₂⟩:=tip_force (m:=m) s r
  unfold LineGuard.bend
  rw [bracket_eq]
  change (2-0)*((0-0)*_-(1-0)*_)+(u-0)*((1-0)*_-(0-0)*_)+(v-0)*((0-0)*_-(0-0)*_)<0
  simp only [gravity,act,LinearMap.coe_mk,AddHom.coe_mk,h₀,h₁,h₂]
  linear_combination j+u*m 3*rise_eq a b-2*m 3*rise_eq a c

end LineBasis
