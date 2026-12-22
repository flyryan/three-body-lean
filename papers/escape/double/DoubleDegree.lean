import DoubleHermite

/-! The mixed character must also have zero residue at infinity.
After removing a cubic primitive this is the top coefficient test. -/
namespace Three.DoubleDegree
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial ExitPole ExitLimitPoly
open ExitQuartic ExitHermite
variable {K E : Type} [Field K] [Field E] [CharZero K]
  {D : E → E} {s x : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b h u v w k : K}

lemma small_rhs [IsAlgClosed K] {N L P T B : K[X]}
    (sn : simple N) (n : L≠0) (h : L ∣ N) (dn : N.natDegree=4)
    (t : 2*N*derivative L-derivative N*L=2*L*T)
    (d : T.natDegree≤2) (c : P.natDegree≤3)
    (e : 2*N*derivative B-derivative N*B=2*(L*P)) : P.natDegree≤2 := by
  have f : L ∣ derivative N*B := by
    rw [show derivative N*B=2*N*derivative B-2*(L*P) by linear_combination -e]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  obtain ⟨U,rfl⟩ := (coprime sn h).dvd_of_dvd_mul_left f
  rw [derivative_mul] at e
  have z : N*derivative U+T*U=P := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:K[X])≠0) n)
    linear_combination e - U*t
  have du : U.natDegree=0 := by
    by_contra g
    have hn : N≠0 := by intro a; simp [a] at dn
    have l : (N*derivative U).natDegree ≤ max P.natDegree (T*U).natDegree := by
      rw [eq_sub_iff_add_eq.mpr z]
      exact natDegree_sub_le _ _
    have r : (T*U).natDegree ≤ T.natDegree+U.natDegree := natDegree_mul_le
    rw [natDegree_mul hn (derivative_ne_zero.mpr g),natDegree_derivative] at l
    omega
  rw [eq_C_of_natDegree_eq_zero du,derivative_C,mul_zero,zero_add,mul_comm] at z
  rw [← z]
  exact (natDegree_C_mul_le ..).trans d

theorem residue [IsAlgClosed K] (p : Param i s j) (l : Law D)
    (d : D s=1) (f : ∀ a,D (i a)=0) (r : sep a b h)
    (e : integrates j D s (i a) (i b) (i h)
      (radius (i a) s * (i u+i v*s+i w*s^2+i k*s^3))) : k=0 := by
  obtain ⟨x,z,ex⟩ := e
  let P := three u v w + C k * X^3
  have y : law (polyMap j) D 1 (Q a 0*Q b h) (Q a 0*P) x := by
    rw [law,derivative_mul,Q_deriv,Q_deriv]
    simp only [Q,P,ExitQuartic.three,map_mul,map_add,map_zero,map_ofNat,map_pow,p.X,p.const,Nat.cast_one]
    unfold size drift radius at ex
    linear_combination 2*ex
  obtain ⟨B,_,g⟩ := ExitPole.polynomial l (by rw [p.X,d]) (fun a=>by rw [p.const,f])
    (product_simple r) z y
  rw [Nat.cast_one,one_mul] at g
  have deg : (Q a 0*Q b h).natDegree=4 := by
    rw [natDegree_mul (Q_ne _ _) (Q_ne _ _),Q_degree,Q_degree]
  have bot := small u v w
  have top : P.natDegree ≤ 3 :=
    (natDegree_add_le _ _).trans (max_le (by omega)
      ((natDegree_C_mul_le ..).trans (by simp)))
  have low := small_rhs (product_simple r) (Q_ne _ _) (dvd_mul_right _ _) deg
    (column _ _ _) (small ..) top g
  have a₀ := coeff_eq_zero_of_natDegree_lt (show P.natDegree < 3 by omega)
  simpa only [P,coeff_add,coeff_C_mul_X_pow,ite_true,
    coeff_eq_zero_of_natDegree_lt (show (three u v w).natDegree < 3 by omega),zero_add] using a₀

end
end Three.DoubleDegree
