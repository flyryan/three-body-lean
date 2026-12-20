import PoleTimeLeading

/-! One explicit physical time and one full block of Cartesian and distance symbols. -/
namespace Three.PoleTime
noncomputable section
open Filter Topology RealPhase
open Data
variable {m : Data} {S : Set Snapshot} {I : Set ℝ} {p v : ℝ → Triple}
variable {t s h : ℝ} {L : V ℝ}


open MvPolynomial
abbrev Law := Sampled.Poly 1

def atTime (t : ℝ) (r : Snapshot) := Sampled.point t (fun _ : Fin 1 => r)
def inTime : Law →+* Polynomial Phase :=
  eval₂Hom (Polynomial.C.comp sc)
    (fun x : Sampled.Var 1 => x.elim Polynomial.X (fun j => Polynomial.C (symbols j.2)))

theorem reads {r : Snapshot} (a : m.Valid r) (t : ℝ) :
    atTime t r = (Polynomial.eval₂RingHom (read r) t).comp inTime := by
  apply MvPolynomial.ringHom_ext
  · intro x
    rw [atTime,Sampled.point,eval_C,RingHom.comp_apply,inTime,eval₂Hom_C,RingHom.comp_apply]
    change x = Polynomial.eval₂ (read r) t (Polynomial.C (sc x))
    rw [Polynomial.eval₂_C,as_scalar a]
  · intro i
    rw [atTime,Sampled.point,eval_X,RingHom.comp_apply,inTime,eval₂Hom_X']
    cases i with
    | none =>
      exact (Polynomial.eval₂_X _ _).symm
    | some i =>
      exact (Polynomial.eval₂_C _ _).symm

theorem evaluate {r : Snapshot} (a : m.Valid r) (t : ℝ) (F : Law) :
    atTime t r F = value (inTime F).coeff (inTime F).natDegree t r := by
  rw [reads a,RingHom.comp_apply]
  exact Polynomial.eval₂_eq_sum_range _ _

lemma embed {r : Snapshot} (a : m.Valid r) (t : ℝ) (f : Phase) :
    atTime t r (Sampled.lift 0 f) = read r f :=
  Sampled.read 0 (fun _ => r) a f

end
end Three.PoleTime
