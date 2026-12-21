module

public import LinePorts.Planar

@[expose] public section
namespace LinePorts
noncomputable section
open scoped Matrix Classical
open Four Beam LineGuard LineRadial
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))


open Finset
namespace Frame
variable (F : Frame)

def loads (m : Col) (J : Label→Label→PS) (P : Jet) (i : Edge) :=
  lane (F.table m) (F.resolve P) i * F.unit J i

lemma force_term (m : Col) (J : Label→Label→PS) (P : Jet) (i : Edge) :
    let j := i.val.1
    let k := i.val.2
    pc (Strait.pull m F.X j k)*F.loads m J P i =
      pc (m k)*J j k*(P k-P j) := by
  dsimp only
  have e : |F.X i.val.2-F.X i.val.1| ≠ 0 :=
    abs_ne_zero.mpr (sub_ne_zero.mpr (F.inj.ne (Ne.symm i.property)))
  have r : (|F.X i.val.2-F.X i.val.1|⁻¹)^3*|F.X i.val.2-F.X i.val.1|^3=1 := by
    rw [←mul_pow,inv_mul_cancel₀ e,one_pow]
  have u:=F.on_pair P m i
  dsimp only at u
  rw [←u]
  unfold Strait.pull loads unit edges
  rw [map_mul,map_mul]
  conv => rhs; lhs;lhs;rw [←mul_one (pc _),←map_one pc,←r,map_mul]
  ring1

lemma force (m : Col) (J : Label→Label→PS) (P : Jet) (v : Cov) (n : ℕ) :
    cf n (scan (F.weights m v) (F.loads m J P)) =
      v (fun i=>cf n (EqualStep.pull m J P i)) := by
  let z : All := fun i j=> vector v i * cf n (pc (m j)*J i j*(P j-P i))
  have d : ∀ i,z i i=0 := by intro i; simp [z]
  rw [scanned,lift_cov]
  simp only [EqualStep.pull,map_sum,mul_sum]
  change _ = ∑ i,∑ j,z i j
  rw [←sum_edges z d,takeWith]
  refine sum_congr rfl fun i _=>?_
  have h:=congrArg (cf n) (F.force_term m J P i)
  rw [PowerSeries.coeff_C_mul] at h
  simp only [weights,edges,z,mul_assoc,h]

end Frame

end

end LinePorts
