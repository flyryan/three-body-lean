import PlaceFinal

/-! Four independent linear rows describe relative velocities along the line. -/
namespace Three.Collinear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {r : Snapshot} {i : Fin 3} {u v : Idx} {P : Ideal Phase}

open MvPolynomial


def atBase (i : Fin 3) : Idx → Idx
  | .inl _ => .inl i
  | .inr _ => .inr i
def axisIndex : Idx → Fin 3 := Sum.elim id id
def row (i : Fin 3) (u : Idx) : Phase :=
  Xcol i*velocity u-Xcol (axisIndex u)*velocity (atBase i u)

def free (i : Fin 3) := Finset.univ.filter (fun u => axisIndex u≠i)
lemma count (i : Fin 3) : (free i).card=4 := by fin_cases i <;> decide

def slideOne (u : Idx) := derivVec (fun j : Idx => if j=u then (1:Phase) else 0)
lemma rule (u) : Law (slideOne u) := deriv_law _
lemma fix (u) (d : domain) : slideOne u (C d)=0 := derivVec_C _ _
lemma delta (u v) : slideOne u (velocity v)=if v=u then 1 else 0 :=
  derivVec_X _ _

lemma coeff (n : u∈free i) (v) :
    slideOne u (row i v)=if v=u then Xcol i else 0 := by
  have a : atBase i v≠u := by
    intro e
    have b := (Finset.mem_filter.mp n).2
    rw [←e] at b
    cases v <;> exact b rfl
  have k (j) : slideOne u (Xcol j)=0 := derivVec_C _ _
  rw [row,(rule u).sub,prodD (rule _),prodD (rule _),k,k,delta,delta,
    ite_eq_right a,zero_mul,zero_mul,mul_zero,zero_add,zero_add,sub_zero]
  split <;> simp

end
end Three.Collinear
