module

public import LineGrain.Lane

@[expose] public section
namespace LineGrain
noncomputable section
open LineRadial LineVary LineBuild PowerSeries Finset
variable {K : Type} [Field K] [CharZero K]
variable {I : Type} [Fintype I] {d : Table I K} {y : Flight I (Biv K)} {n : ℕ}

variable {x z : PS K}

omit [CharZero K] in
lemma straight_cost (c : K) : Budget 0 (straight c) := by
  apply Budget.one.add
  have a : Cap 2 (strain c) := by
    rw [strain,pow_two]
    exact Cap.high.add (Cap.wide.prod ((Cap.point c).times (Cap.point c)) (by decide))
  exact Budget.factor a Budget.clock.sq (by decide)

lemma cut_inv (u : Budget 0 x) (v : Budget 0 z) (h : Budget 1 (x-z)) :
    Budget 1 (inverse (liftBank K) x-inverse (liftBank K) z) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i prev =>
    rw [map_sub]
    cases i with
    | zero => rw [rec_zero,rec_zero,sub_self];exact Cap.zero _
    | succ n =>
      rw [rec_step,rec_step,←mul_sub,←sum_sub_distrib]
      apply Cap.times (issued _).neg
      apply Cap.sum
      intro j r
      have:=mem_range.mp r
      have a:=h (j+1)
      rw [map_sub] at a
      have b:=prev (n-j) (by omega)
      rw [map_sub] at b
      rw [show ∀ w a b c d:Biv K,w*a*b-w*c*d=w*((a-c)*b+c*(b-d)) by intros;ring1]
      exact (weight K n j).times ((a.prod (invCost u (n-j)) (by omega)).add
        ((v (j+1)).prod b (by omega)))

def radialPart (c : K) := inverse (liftBank K) (straight c)

theorem initial_force (d : Table I K) (i : I) :
    Budget 1 ((universal d).f i-radialPart (d.t i)) := by
  have g : step (liftBank K) (push pin d) (width K) (height K) (universal d)=universal d :=
    (contract _ _ _ _).equilibrium (emptyFlight I _)
  have o:=(LineBuild.stationary g).2.2.2.2 i
  rw [o,radialPart]
  have a:=free d
  exact cut_inv (bound_rad (y:=universal d) d a.u a.m a.z i) (straight_cost _) (strip d a i)

lemma edge_u (d : Table I K) (i : I) :
    Budget 1 (load (push pin d) (universal d) (universal d).u i-radialPart (d.t i)) := by
  have t:=((axial (free d) d i).mul ((free d).f i)).add (initial_force d i)
  simp only [sub_mul,one_mul,sub_add_sub_cancel] at t
  exact t

lemma edge_z (d : Table I K) (i : I) :
    Budget 2 (load (push pin d) (universal d) (universal d).z i-X*radialPart (d.t i)) := by
  have t:=((vertical (free d) d i).mul ((free d).f i)).add
    (Budget.clock.mul (initial_force d i))
  rw [sub_mul,mul_sub,sub_add_sub_cancel] at t
  exact t

end

end LineGrain
