import FibreAxes

namespace Three.RealPhase.Fibre
noncomputable section
variable {E : Type} [Field E] [CharZero E] {n x y : V E}

lemma make_axes [IsAlgClosed E] (s : n ⋆₃ n=1) :
    ∃ A : Axes E, A.n=n := by
  obtain ⟨i,w⟩ := tangent_axis s
  obtain ⟨a,t⟩ := normalized w
  obtain ⟨j,k⟩ := IsAlgClosed.exists_pow_nat_eq (-1:E) (show 0<2 by decide)
  rw [sq] at k
  let e := a • (n ×₃ unit i)
  let f := n ×₃ e
  have b : n ⋆₃ e=0 := by rw [dot_comm,show e=a • (n ×₃ unit i) from rfl,mul_dot,cross_dot_l,mul_zero]
  have c : f ⋆₃ f=1 := by
    rw [show f=n ×₃ e from rfl,cross_sq,s,b,show e ⋆₃ e=1 from t]
    norm_num
  have l : n ⋆₃ f=0 := (dot_comm n f).trans (cross_dot_l _ _)
  have r : e ⋆₃ f=0 := (dot_comm e f).trans (cross_dot_r _ _)
  have o : e ×₃ f=n := by
    rw [show f=n ×₃ e from rfl,double_cross,show e ⋆₃ e=1 from t,dot_comm e,b,
      one_smul,zero_smul,sub_zero]
  refine ⟨⟨n,e,f,j,s,t,c,b,l,r,o,k,?_⟩,rfl⟩
  intro Z z u
  have v : Z ∘ (n ×₃ unit i)=0 := by
    rw [dif_cross z,u,unit_fixed z,zero_cross,cross_zero,zero_add]
  have g : Z ∘ e=0 := normalize_fixed z v t
  refine ⟨g,?_,?_⟩
  · rw [show f=n ×₃ e from rfl,dif_cross z,u,g,zero_cross,cross_zero,zero_add]
  · exact z.root (r:=j) (by rw [k];exact z.ker.neg_mem z.ker.one_mem) (by rw [k];simp)

structure Aligned (A : Axes E) (x y : V E) : Prop where
  nx : A.n ⋆₃ x=0
  ny : A.n ⋆₃ y=0
  nz : (x ×₃ y) ⋆₃ A.n≠0

lemma align [IsAlgClosed E] (s : (x ×₃ y) ⋆₃ (x ×₃ y)≠0) :
    ∃ A : Axes E, Aligned A x y := by
  obtain ⟨a,t⟩ := normalized s
  obtain ⟨A,h⟩ := make_axes t
  refine ⟨A,⟨?_,?_,?_⟩⟩
  · rw [h,mul_dot,cross_dot_l,mul_zero]
  · rw [h,mul_dot,cross_dot_r,mul_zero]
  · intro k
    have u := A.nn
    rw [h,mul_dot,←h,k,mul_zero] at u
    exact zero_ne_one u

variable {A : Axes E} {Z : E → E}

def Axes.Fixed (A : Axes E) (Z : E → E) : Prop :=
  Z ∘ A.n=0 ∧ Z ∘ A.e=0 ∧ Z ∘ A.f=0 ∧ Z A.j=0

lemma Aligned.fixed (s : Aligned A x y) (z : Law Z)
    (a : A.n ⋆₃ (Z ∘ x)=0) (b : A.n ⋆₃ (Z ∘ y)=0) : A.Fixed Z := by
  have r : Z ∘ A.n=0 := by
    apply perp_zero s.nz
    · have k := dif_dot z A.n x
      rw [s.nx,z.zero,a,add_zero] at k
      exact (dot_comm _ _).trans k.symm
    · have k := dif_dot z A.n y
      rw [s.ny,z.zero,b,add_zero] at k
      exact (dot_comm _ _).trans k.symm
    · have k := dif_sq z A.n
      rw [A.nn,z.one] at k
      exact (mul_eq_zero.mp k.symm).resolve_left (by norm_num)
  exact ⟨r,A.rigid Z z r⟩

end
end Three.RealPhase.Fibre
