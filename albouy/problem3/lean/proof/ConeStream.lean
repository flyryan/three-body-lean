import ConeResidue

/-! The ordinary position grading and free derivative descend through
the kinetic equation, whose coefficients do not involve position. -/
namespace Three
noncomputable section
open MvPolynomial

namespace ConeChart
variable (T : Poly ℝ)

def streamQ (p : Ring T) := derivVec (fun i => C (cut T (X i))) p
lemma stream_rule : Law (streamQ T) := deriv_law _
lemma stream_lower {p : Ring T} (h : streamQ T p≠0) :
    (streamQ T p).totalDegree < p.totalDegree :=
  drop_degree (fun i => by simp) h

lemma flatten_onto : Function.Surjective (flatten T) :=
  MvPolynomial.map_surjective (cut T) (cut_onto T)
lemma flat_C (p : Poly ℝ) : flatten T (C p)=C (cut T p) := map_C _ _
lemma flat_X (i : Idx) : flatten T (X i)=X i := map_X _ _

lemma flat_stream (p : Raw ℝ) : flatten T (stream p)=streamQ T (flatten T p) := by
  have h : Law (stream (R:=ℝ)) := deriv_law _
  induction p using MvPolynomial.induction_on with
  | C c => rw [flat_C];simp [stream,streamQ]
  | add p q a b => rw [map_add,h.add,map_add,a,b,(stream_rule T).add]
  | mul_X p i a =>
    rw [map_mul,prodD h,map_add,map_mul,map_mul,a,prodD (stream_rule T),flat_X]
    rw [stream,derivVec_X,flat_C,streamQ,streamQ,derivVec_X]

end ConeChart
namespace RealPhase.Data
variable (m : Data)

abbrev BasePoly := ConeChart.Ring m.basicT
abbrev ConeRing := Three.hypersurface m.system.kin

def tables : m.BasePoly →+* m.ConeRing := ConeChart.realize positions m.basic_system
def posC : Poly ℝ →+* m.BasePoly := ConeChart.position m.basicT

lemma tables_inj : Function.Injective m.tables :=
  ConeChart.realize_injective positions m.basic_system m.basic_solves pos_inj

lemma tables_pos (p) : m.tables (m.posC p)=cut m.system.kin (C (positions p)) :=
  ConeChart.realize_position positions m.basic_system p

lemma tables_C (p : Poly ℝ) :
    m.tables (C (cut m.basicT p))=cut m.system.kin (MvPolynomial.map chart.e p) :=
  ConeChart.realize_C positions m.basic_system p

lemma tables_X (i : Idx) : m.tables (X i)=cut m.system.kin (C (positions (X i))) :=
  ConeChart.realize_X positions m.basic_system i

lemma tables_flat (p : Raw ℝ) :
    m.tables (ConeChart.flatten m.basicT p)=cut m.system.kin (chart.lift p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [ConeChart.flat_C,Chart.lift_C,m.tables_C]
  | add p q a b => rw [map_add,map_add,a,b,map_add,map_add]
  | mul_X p i a =>
    rw [map_mul,map_mul,a,map_mul,map_mul,ConeChart.flat_X,Chart.lift_X,m.tables_X]
    cases i <;> rfl

lemma tables_flow {Y : m.ConeRing → m.ConeRing}
    (l : Projected (cut m.system.kin) m.system.D Y) (p : m.BasePoly) :
    Y (m.tables p)=m.tables (ConeChart.streamQ m.basicT p) := by
  obtain ⟨r,rfl⟩ := ConeChart.flatten_onto m.basicT p
  rw [←ConeChart.flat_stream,m.tables_flat,m.tables_flat,l.agree,
    lift_der chart m.system.free m.system.dc]

lemma raw_range (x : m.ConeRing) :
    x∈m.tables.range ↔ ∃ p∈chart.L, cut m.system.kin p=x := by
  constructor
  · rintro ⟨p,rfl⟩
    obtain ⟨q,rfl⟩ := ConeChart.flatten_onto m.basicT p
    exact ⟨_,⟨q,rfl⟩,(m.tables_flat q).symm⟩
  · rintro ⟨_,⟨q,rfl⟩,rfl⟩
    exact ⟨_,m.tables_flat q⟩

lemma cone_diff : ∃ Y, Projected (cut m.system.kin) m.system.D Y :=
  project_cut m.system.law (by rw [m.system.stream_kin];exact dvd_zero _)

lemma posC_nonzero {d : Poly ℝ} (n : d≠0) : m.posC d≠0 := by
  have _i := m.basic_span
  exact (map_ne_zero_iff _ (MvPolynomial.map_injective (σ:=Idx)
    (ConeChart.scalar m.basicT) (ConeChart.scalar m.basicT).injective)).mpr n

#print axioms tables_flow
end RealPhase.Data
end
end Three
