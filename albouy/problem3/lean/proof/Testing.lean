import Edges
/-! Generic independence tests in the velocity polynomial ring.
An individual phase point may violate these tests. No such special
point is excluded from the polynomial identities. -/
namespace Three
noncomputable section
open MvPolynomial
def Edge.other : Edge → Edge
  | .x => .y
  | .y => .x
  | .z => .x

namespace System
variable {R K : Type*} [Field R] [Field K] (M : System R K)

lemma prescribe (e) (a b : V K) : ∃ v : Idx → K, eval v ∘ M.vel e=a ∧
    eval v ∘ M.vel e.other=b := by
  cases e with
  | x => exact ⟨pack a b,by funext i;simp [vel,left,pack],
      by funext i;simp [vel,Edge.other,right,pack]⟩
  | y => exact ⟨pack b a,by funext i;simp [vel,right,pack],
      by funext i;simp [vel,Edge.other,left,pack]⟩
  | z => exact ⟨pack b (a-b),by funext i;simp [vel,left,right,pack],
      by funext i;simp [vel,Edge.other,left,pack]⟩

lemma at_edge (e) (v : Idx → K) : eval v ∘ M.q e=M.edge e := by
  funext i;simp [q,coeffs]

lemma v2_ne (e) : M.vel e ⋆₃ M.vel e≠0 := by
  obtain ⟨v,h⟩ := (M.velocity e).onto (M.edge e)
  intro bad
  have t := congrArg (eval v) bad
  rw [map_dot,h,map_zero] at t
  exact M.edge_nz e t

lemma alpha_ne (e) : M.q e ⋆₃ M.vel e≠0 := by
  obtain ⟨v,h⟩ := (M.velocity e).onto (M.edge e)
  intro bad
  have t := congrArg (eval v) bad
  rw [map_dot,h,M.at_edge,map_zero] at t
  exact M.edge_nz e t

lemma determinant (e) : det2 (M.vel e) (M.vel e.other)≠0 := by
  obtain ⟨v,h,k⟩ := M.prescribe e (unit 0) (unit 1)
  intro bad
  have t := congrArg (eval v) bad
  rw [det2,map_sub,map_mul,map_pow,map_dot,map_dot,map_dot,h,k,map_zero] at t
  simp [unit,dot3] at t

lemma triple (e) : (M.vel e ×₃ M.vel e.other) ⋆₃ M.q e≠0 := by
  intro bad
  have h (a b : V K) : (a ×₃ b) ⋆₃ M.edge e=0 := by
    obtain ⟨v,l,r⟩ := M.prescribe e a b
    have t := congrArg (eval v) bad
    rwa [map_dot,map_cross,l,r,M.at_edge,map_zero] at t
  have z : M.edge e=0 := by
    funext i
    fin_cases i
    · simpa [dot3,cross,unit] using h (unit 1) (unit 2)
    · simpa [dot3,cross,unit] using h (unit 2) (unit 0)
    · simpa [dot3,cross,unit] using h (unit 0) (unit 1)
  exact M.edge_nz e (by rw [z,zero_dot])

end System
end
end Three
