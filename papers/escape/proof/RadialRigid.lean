import RadialMixed

/-! At a triangle, the only motions invisible to all three
radial rates are infinitesimal rigid motions. Work in physical vectors. -/
namespace Three.RealPhase.Data.Radial
noncomputable section
open Restriction

def difference (u w : Triple) : Triple := ⟨u.a-w.a,u.b-w.b,u.c-w.c⟩
def rotated (q : Triple) (l : V ℝ) : Triple := ⟨q.a ×₃ l,q.b ×₃ l,q.c ×₃ l⟩

lemma subtract (a b l : V ℝ) : (a-b) ×₃ l=a ×₃ l-b ×₃ l := by
  rw [cross_flip,cross_diff,cross_flip l a,cross_flip l b,neg_sub_neg,neg_sub]

variable {m : Data} {q u w : Triple}

lemma spin_center (b : m.Centered q) (l) : m.Centered (rotated q l) := by
  simp only [Centered,rotated]
  rw [←scaled_cross,←scaled_cross,←scaled_cross,←sum_cross,←sum_cross,b,zero_cross]

lemma difference_center (c : m.Centered u) (d : m.Centered w) :
    m.Centered (difference u w) := by
  simp only [Centered,difference,smul_sub]
  rw [sub_add_sub_comm,sub_add_sub_comm,c,d,sub_zero]

lemma rigid (b : m.Centered q) (c : m.Centered u) (d : m.Centered w) (n : area (q,u)≠0)
    (a : radial (q,u)=radial (q,w)) : ∃ l, difference u w=rotated q l := by
  let x := q.b-q.a
  let y := q.c-q.b
  let p := (u.b-u.a)-(w.b-w.a)
  let r := (u.c-u.b)-(w.c-w.b)
  have g (e) : edgeAt q.pair e ⋆₃ (edgeAt u.pair e-edgeAt w.pair e)=0 := by
    rw [dot_sub];exact sub_eq_zero.mpr (congrFun a e)
  have i : x ⋆₃ p=0 := by simpa only [Triple.ex] using g .x
  have j : y ⋆₃ r=0 := by simpa only [Triple.ey] using g .y
  have k := g .z
  rw [at_z,at_z,at_z,add_sub_add_comm,q.ex,q.ey,u.ex,u.ey,w.ex,w.ey] at k
  have h : (x+y) ⋆₃ (p+r)=0 := k
  rw [add_dot,dot_add,dot_add,i,j,zero_add,add_zero,add_comm] at h
  have t : x ×₃ y≠0 := n
  have v : x≠0 := fun z => t (by rw [z,zero_cross])
  have z : det2 x y≠0 := by rw [det2,←cross_sq];exact (norm_positive t).ne'
  obtain ⟨l,k₁,k₂⟩ := angular_covector (norm_positive v).ne' z i j h
  refine ⟨l,?_⟩
  rw [←m.centered_body (difference_center c d),←m.centered_body (spin_center b l)]
  congr 1
  simp only [Triple.pair,difference,rotated,sub_sub_sub_comm (u.b) (w.b) (u.a),
    sub_sub_sub_comm (u.c) (w.c) (u.b),←subtract]
  rw [show (u.b-u.a)-(w.b-w.a)=(q.b-q.a) ×₃ l from k₁,
      show (u.c-u.b)-(w.c-w.b)=(q.c-q.b) ×₃ l from k₂]

end
end Three.RealPhase.Data.Radial
