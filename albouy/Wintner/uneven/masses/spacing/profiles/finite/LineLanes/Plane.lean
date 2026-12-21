module

public import LineLanes.Project

@[expose] public section
namespace LineLanes
open Data
variable {K : Type} [Field K] [CharZero K]


/-- All supported solutions are accounted for by the two evaluations and one
directional derivative. In particular no coefficient involving n survives. -/
theorem kernel {x : ℕ → K} (h : solves x laws) :
    ∃ u v t : K, ∀ j, legal j → x j=u*phi j + v*psi j + t*chi j := by
  let t:= -x 0/11988
  let v:= (x 1458 - x 1459 - 15744*t)/144
  let u:= (24*v + 15944*t - x 1458)/24
  let y (j : ℕ) := x j-u*phi j-v*psi j-t*chi j
  have d : solves y laws:=((h.sub null_phi u).sub null_psi v).sub null_chi t
  have y0 : y 0=0 := by
    unfold y
    rw [show phi 0=0 by decide,show psi 0=0 by decide,show chi 0 = -11988 by decide]
    norm_num [u,v,t]
  have y1 : y 1458=0 := by
    unfold y
    rw [show phi 1458 = -24 by decide,show psi 1458=24 by decide,show chi 1458=15944 by decide]
    norm_num [u,v,t]
    ring1
  have y2 : y 1459=0 := by
    unfold y
    rw [show phi 1459 = -24 by decide,show psi 1459 = -120 by decide,show chi 1459=200 by decide]
    norm_num [u,v,t]
    ring1
  refine ⟨u,v,t,fun j l=>?_⟩
  have w:=zeroes d y0 y1 y2 l
  rw [←sub_eq_zero]
  convert w using 1
  unfold y
  ring1

theorem no_y {x : ℕ → K} (h : solves x laws) {j : ℕ} (l : legal j) (w : iy j ≠ 0) :
    x j=0 := by
  obtain ⟨u,v,t,d⟩:=kernel h
  rw [d j l]
  simp [phi,psi,chi,w]

end LineLanes
