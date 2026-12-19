import RankNormal

/-! Every component of every energy and angular vector level has
height four and is dominant over the full position algebra. -/
namespace Three.RealPhase.Data
noncomputable section
open Symmetry MvPolynomial
variable {m : Data} {P Q : Ideal Phase} {h : ℝ} {ℓ : V ℝ}

lemma x_first (m : Data) (ℓ : V ℝ) (i) :
    m.impulse 0 (unit i) (m.errL ℓ ⋆₃ Xcol)=normalXY i := by
  rw [m.dot_x_imp,cycle_dot,cycle_dot,dot_unit];rfl
lemma y_first (m : Data) (ℓ : V ℝ) (i) :
    m.impulse (unit i) 0 (m.errL ℓ ⋆₃ Ycol)= -normalXY i := by
  rw [m.dot_y_imp,cycle_dot,cycle_dot,dot_unit,cross_flip];rfl

lemma angular_horizontal (p : P.IsPrime) (t : P.height≤3) (k : ∀ i, m.errL ℓ i∈P) :
    P.height=3 ∧ Horizontal P := by
  obtain ⟨i,n⟩ := m.noncol_low p k t
  have a := dot_mem_col k Xcol
  have b := dot_mem_col k Ycol
  have d := m.impulse_law 0 (unit i)
  have e := m.impulse_law (unit i) 0
  have f := m.impulse_law Ycol 0
  have u : m.impulse 0 (unit i) (m.errL ℓ ⋆₃ Ycol)=0 := by rw [m.dot_y_imp,cross_zero,zero_dot]
  have v : m.impulse 0 (unit i) (m.errL ℓ i)=0 := by
    rw [m.basis_imp,cross_zero,zero_add,cross_self_comp]
  have w : m.impulse (unit i) 0 (m.errL ℓ i)=0 := by
    rw [m.basis_imp,cross_zero,add_zero,cross_self_comp]
  have j : m.impulse Ycol 0 (m.errL ℓ i)=normalXY i := by
    rw [m.basis_imp,cross_zero,add_zero];rfl
  have s := (by rw [m.x_first];exact n :
    m.impulse 0 (unit i) (m.errL ℓ ⋆₃ Xcol)∉P)
  have z := (by rw [m.y_first];simpa using n :
    m.impulse (unit i) 0 (m.errL ℓ ⋆₃ Ycol)∉P)
  obtain ⟨U,hU,uP,tU,r⟩ := drop_one (n:=2) d p (by norm_num;exact t) a s
  obtain ⟨V,hV,vU,tV,l⟩ := drop_one (n:=1) e hU (by norm_num;exact tU) (r _ b u) (fun y => z (uP.le y))
  have q := l _ (r _ (k i) v) w
  obtain ⟨W,hW,wV,tW,o⟩ := drop_one (n:=0) f hV (by simpa using tV) q
    (fun y => n (uP.le (vU.le (by rw [←j];exact y))))
  have top := Ideal.height_eq_zero_iff_eq_bot.mp (le_antisymm tW bot_le)
  refine ⟨le_antisymm t ?_,?_⟩
  · have v₁ := Ideal.height_add_one_le_of_lt_of_isPrime wV
    have v₂ := Ideal.height_add_one_le_of_lt_of_isPrime vU
    have v₃ := Ideal.height_add_one_le_of_lt_of_isPrime uP
    have r' := (add_le_add_left ((add_le_add_left v₁ 1).trans v₂) 1).trans v₃
    rwa [top,Ideal.height_bot,zero_add,show (1:ℕ∞)+1+1=3 by norm_num] at r'
  intro c nc hc
  have k' := o _ (l _ (r _ hc (derivVec_C _ _)) (derivVec_C _ _)) (derivVec_C _ _)
  rw [top,Ideal.mem_bot] at k'
  exact nc (by simpa using congrArg (MvPolynomial.eval (0:Idx → domain)) k')
end
end Three.RealPhase.Data

namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial
variable {m : Data} {P : Ideal Phase} {h : ℝ} {ℓ : V ℝ}

lemma shell_rank (p : P.IsPrime) (t : P.height≤4) (k : m.joint h ℓ≤P) :
    P.height=4 ∧ Horizontal P := by
  obtain ⟨Q,q,s,l,r⟩ := m.after_h p k
  have b := rank_step p q s (n:=3) (by norm_num;exact t)
  obtain ⟨u,v⟩ := angular_horizontal q b l
  have e := Ideal.height_add_one_le_of_lt_of_isPrime s
  rw [u,show (3:ℕ∞)+1=4 by norm_num] at e
  exact ⟨le_antisymm t e,fun _ n a => v _ n (r _ a)⟩

theorem shell_horizontal (k : P∈(m.joint h ℓ).minimalPrimes) :
    P.height=4 ∧ Horizontal P := shell_rank k.1.1 (joint_upper k) k.1.2

theorem shell_count (m : Data) (h : ℝ) (ℓ : V ℝ) : (m.joint h ℓ).height=4 := by
  obtain ⟨r,c,b,l⟩ := m.realize_joint h ℓ
  have u : m.joint h ℓ≤RingHom.ker (observe (relative r)) := by
    apply joint_le.mpr
    constructor
    · rw [RingHom.mem_ker,map_sub,read_energy c,read_scalar c,b,sub_self]
    intro i
    rw [RingHom.mem_ker,map_sub,read_scalar c,sub_eq_zero]
    exact congrFun ((read_angular c).trans l) i
  have := RingHom.ker_isPrime (observe (relative r))
  obtain ⟨P,p,_⟩ := Ideal.exists_minimalPrimes_le u
  refine le_antisymm ((Ideal.height_mono p.1.2).trans (joint_upper p)) ?_
  rw [Ideal.height_eq_inf_minimalPrimes]
  exact le_iInf₂ fun Q q => (shell_horizontal q).1.ge

#print axioms shell_horizontal
#print axioms shell_count
end
end Three.RealPhase.Data
