import LockWeights

namespace Three.Locked
noncomputable section
open Filter Topology
variable {f g : Curve} {x y u v p q d e : ℝ}

/-! Scalar product identities before differentiation. The cross term
only uses nonzero transverse denominators 1±β on a neighborhood of zero. -/

lemma own_norm {k z h α β : ℝ} (n : k≠0) (u : 1+β≠0) :
    lateral k z h α β ^2+vertical k z h α β ^2 =
    2*(1+h^2)*unitSq k z α β := by
  have g (T K R : ℝ) (a : K≠0) (b : R≠0) (c : R^2=T^2+K^2) :
      ico h T K R ^2+isi h T K R ^2 =
      2*(1+h^2)*((K⁻¹)^2-T*(K⁻¹)^2*R⁻¹) := by
    unfold ico isi
    field_simp
    linear_combination -(1+h^2)*c
  exact g _ _ _ u (rho_ne n u) (rho_sq _ _ n)

set_option maxHeartbeats 850000 in
lemma bridge_id {z h α β : ℝ} {a b : ℝ} (u : 1+β≠0) (v : 1+ -β≠0) :
    ico h (z+α) (1+β) a * ico h (z+ -α) (1+ -β) b -
    isi h (z+α) (1+β) a * isi h (z+ -α) (1+ -β) b =
    ((1-h^2)+(4*h*(z-α*β)-(1-h^2)*(z^2-α^2))*modPair β)*(a⁻¹*b⁻¹)+
    (-(1-h^2)*modPair β+
      ((-2*h*(1+β)⁻¹+(1-h^2)*((z+ -α)*modPair β))*b⁻¹+
       (-2*h*(1+ -β)⁻¹+(1-h^2)*((z+α)*modPair (-β)))*a⁻¹)) := by
  simp only [ico,isi,modPair,neg_neg]
  generalize a⁻¹=A, b⁻¹=B
  field_simp
  ring

lemma bridge_dot {k z h α β : ℝ} (u : 1+β≠0) (v : 1+ -β≠0) :
    lateral k z h α β * lateral k z h (-α) (-β) -
    vertical k z h α β * vertical k z h (-α) (-β) =
    bridge k z h (1-h^2) α β := by
  simp only [bridge,both,single,lateral,vertical,cord,neg_neg]
  exact bridge_id u v

end
end Three.Locked
