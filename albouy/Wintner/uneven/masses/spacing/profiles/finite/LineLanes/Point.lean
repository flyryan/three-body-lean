module

public import LineLanes.Plane

@[expose] public section
namespace LineLanes
open Data
variable {K : Type} [Field K]


def monomial (k n w : K) (i : ℕ) : K := k^ix i * n^iy i * w^iz i

def obs (k n w b a e : K) (i : ℕ) :=
  (if part i=0 then b else if part i=1 then a else e) * monomial k n w i

lemma shifted {k n w b a e : K} (h : satisfies (obs k n w b a e)) :
    solves (obs k n w b a e) laws := by
  refine lift_simple h fun j=>⟨monomial k n w j,?_⟩
  intro i g
  unfold obs monomial
  rw [g.x,g.y,g.z,g.same,pow_add,pow_add,pow_add]
  ring1

/-- The reduced coefficient test on a physical point with nonzero n. -/
theorem rule_out [CharZero K] {k n w b a e : K} (hn : n ≠ 0)
    (h : satisfies (obs k n w b a e)) : b=0 ∧ a=0 ∧ e=0 := by
  have z:=shifted h
  have z0:=no_y z (j:=18) (by decide) (by decide)
  have z1:=no_y z (j:=1476) (by decide) (by decide)
  have z2:=no_y z (j:=2934) (by decide) (by decide)
  norm_num [obs,monomial,part,ix,iy,iz] at z0 z1 z2
  exact ⟨z0.resolve_right hn,z1.resolve_right hn,
    z2.resolve_right hn⟩

#print axioms rule_out

end LineLanes
