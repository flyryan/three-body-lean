import PlaceWing

/-! Changing the altitude freely over the normalized base and the projective altitude direction. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {E : Type} [Field E] {c : ℝ →+* E} {D F Z : E → E}
  {U V' X Y : V E} {r s a b : E}


lemma Wing.active [CharZero E] (w : Wing r s X) (d : Law D)
    (f : D r=0) (g : D ∘ X=X) (j) (n : X j≠0) :
    D (normed X (r+s) j)≠0 := by
  intro a
  have t : (r+s)*(normed X (r+s) j)=X j := congrFun (unnorm X w.sum) j
  have b := congrArg D t
  rw [prodD d,d.add,f,a,show D (X j)=X j from congrFun g j,zero_add,mul_zero,add_zero] at b
  have i : D s=r+s := mul_right_cancel₀
    (right_ne_zero_of_mul (t.trans_ne n)) (b.trans t.symm)
  have h := congrArg D w.eqn
  rw [prodD d,d.add,prodD d,dif_sq d,g,f,i] at h
  apply mul_ne_zero (mul_ne_zero two_ne_zero w.base) w.sum
  linear_combination h - 2*w.eqn

lemma toAxis (r : E) (j) (n : X j≠0) :
    normed X r=normed X r j • normed X (X j) := by
  unfold normed
  rw [smul_smul,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_inv_cancel₀ n,mul_one]

lemma toLine (x : E) (j) (n : X j≠0) :
    (x*X j) • normed X (X j)=x • X := by
  rw [mul_smul,unnorm X n]

lemma Wing.pivot [CharZero E] (w : Wing r s X) (d : Delta c D)
    (f : D r=0) (g : D ∘ X=X) (j) (n : X j≠0) (x : E) :
    ∃ P : Link c c, (∀ z, D z=0 → P.rel z z) ∧ P.vec (normed X (r+s)) (x • X) := by
  obtain ⟨P,h,l⟩ := freely d (w.active d.law f g j n) (x * X j)
  have b : D ∘ normed X (X j)=0 :=
    Place.still d.law n (a:=1) ((congrFun g j).trans (one_mul _).symm) (g.trans (one_smul _ _).symm)
  have u := P.scale l (show P.vec (normed X (X j)) (normed X (X j)) from
    fun i => h _ (congrFun b i))
  rw [←toAxis (r+s) j n,toLine _ j n] at u
  exact ⟨P,h,u⟩

end
end Three.Place
