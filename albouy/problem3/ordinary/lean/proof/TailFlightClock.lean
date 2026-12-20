import TailChartFinal

/-! Ordinary elapsed time and its compact coordinate. The release is an interior point. -/
namespace Three.TailFlight
noncomputable section
open RealPhase PathForce TailKernel TailChart Filter Topology Set
variable {m : Data} {a b : Point} {k T σ d ν : ℝ} {H : Track}

def clock (T : ℝ) := (Real.sqrt (T+4))⁻¹

theorem rad_pos (h : -3 < T) : 0 < Real.sqrt (T+4) := Real.sqrt_pos.mpr (by linarith)

theorem clock_pos (h : -3 < T) : 0 < clock T := inv_pos.mpr (rad_pos h)

theorem clock_eq (h : -3 < T) : (T+4) * clock T ^ 2 = 1 := by
  have w : 0 < T+4 := by linarith
  rw [clock, inv_pow, Real.sq_sqrt w.le, mul_inv_cancel₀ w.ne']

theorem clock_mem (h : -3 < T) : clock T ∈ unitInterval := by
  have w := rad_pos h
  have t := Real.sq_sqrt (show 0 ≤ T+4 by linarith)
  have c : 1 ≤ Real.sqrt (T+4) := by nlinarith
  exact ⟨(clock_pos h).le, inv_le_one_of_one_le₀ c⟩

def index (h : -3 < T) : J := ⟨_,clock_mem h⟩

theorem index_def (h : -3 < T) : (index h:ℝ) = clock T := rfl

theorem clock_rate (h : -3 < T) :
    HasDerivAt clock (-(clock T ^ 3)/2) T := by
  have p : 0 < T+4 := by linarith
  have q := (rad_pos h).ne'
  have g := (((hasDerivAt_id' T).add_const 4).sqrt p.ne').inv q
  convert! g using 1
  unfold clock
  field_simp

theorem clock_log (h : -3 < T) :
    HasDerivAt (fun u => 2*Real.log (clock u)) (-(clock T ^ 2)) T := by
  have q := (clock_pos h).ne'
  convert! ((clock_rate h).log q).const_mul 2 using 1
  field_simp

theorem clock_square (h : -3 < T) :
    HasDerivAt (fun u => clock u ^ 2) (-(clock T ^ 4)) T := by
  convert! (clock_rate h).pow 2 using 1
  norm_num
  ring

theorem clock_zero : clock 0 = 1/2 := by
  have t : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [clock,zero_add,t,one_div]

theorem P_time (f : Track) (h : -3 < T) :
    HasDerivAt (fun u => P f (clock u)) ((-(clock T ^ 3)/2) • view f (index h)) T :=
  (P_rate f (index h)).scomp_of_eq T (clock_rate h) rfl

theorem M_time (f : Track) (h : -3 < T) :
    HasDerivAt (fun u => M f (clock u))
      ((-(clock T ^ 3)/2) • (clock T ^ 2 • view f (index h))) T :=
  (M_rate f (index h)).scomp_of_eq T (clock_rate h) rfl

end
end Three.TailFlight
