import FreeTangentRates

/-! A mixed derivative identity with one position variation suffices. -/
namespace Three.FreeTangent
noncomputable section
open RealPhase PathForce TailKernel TailChart LaunchChart MassForm Filter Topology
variable {m : Data} {σ t : ℝ} {p z : State} {x y v : Point} {r : J}


def balance (m : Data) (σ : ℝ) (p : State) (x : Point) (z : State) (t : ℝ) :=
  omega m (tangent m σ p (x,0) t) z + pair m (tangent m σ p z t).2 x

theorem balance_zero (m : Data) (σ : ℝ) (p : State) (x : Point) (z : State) :
    balance m σ p x z 0=0 := by
  simp only [balance,omega,tangent,top,smul_zero,map_zero,position_zero,momentum_zero,
    MassForm.zero,sub_zero,add_zero]

theorem balance_cont (m : Data) (σ : ℝ) (p : State) (x : Point) (z : State) (r : J) :
    ContinuousAt (balance m σ p x z) (r:ℝ) := by
  have v (u : State) := momentum_rate σ (jac m (top σ p) (top σ u))
    (changeField m σ p u) r
  have w := position_rate (jac m (top σ p) (top σ (x,0))) (changeField m σ p (x,0)) r
  exact (((linear_rate m w z.2).sub (linear_rate m (v (x,0)) z.1)).add
    (linear_rate m (v z) x)).continuousAt

theorem cancel (m : Data) (a : Apart q) (s : σ^2=1) (t : ℝ) (x : Point) (z : State) :
    pair m ((2*t*(1-4*t^2)) • jac m q x) z.2 -
    pair m ((-2*σ*t) • jac m q (U σ (x,0) t)) z.1 +
    pair m ((-2*σ*t) • jac m q (U σ z t)) x = 0 := by
  simp only [U_form,smul_zero,add_zero,map_smul,map_add,MassForm.times,plus]
  rw [symmetric m a z.1 x,symmetric m a z.2 x]
  linear_combination (-2*t*(1-4*t^2)*pair m (jac m q x) z.2)*s

theorem balance_rate (m : Data) (s : σ^2=1) (g : Clear p)
    (x : Point) (z : State) (r : J) (n : (r:ℝ)≠0) :
    HasDerivAt (balance m σ p x z) 0 (r:ℝ) := by
  have a := linear_rate m (tangent_fst m s g x r n) z.2
  have b := linear_rate m (tangent_snd m s g (x,0) r) z.1
  have c := linear_rate m (tangent_snd m s g z r) x
  have h := (a.sub b).add c
  rw [cancel m (show Apart (U σ p r) from g.free s r) s] at h
  exact h

end
end Three.FreeTangent
