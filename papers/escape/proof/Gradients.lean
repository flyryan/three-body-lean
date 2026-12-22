import Residue
import Parallel

/-! Weighted coordinate gradients and the three tests. -/
namespace Three
noncomputable section
open MvPolynomial
variable {R K : Type*} [Field R] [Field K] [CharZero K]
lemma unit_expansion {A : Type*} [CommRing A] (a : V A) :
    a=a 0 • unit 0+a 1 • unit 1+a 2 • unit 2 := by
  funext i;fin_cases i <;> simp [unit]

namespace System
variable (M : System R K) {G : Poly K}

def gradQ (e : Edge) (G : Poly K) : V (Poly K) := fun j => M.Q e (unit j) G
def gradV (e : Edge) (G : Poly K) : V (Poly K) := fun j => M.Vd e (unit j) G

lemma Q_dot (e a p) : M.Q e a p=a ⋆₃ M.gradQ e p := by
  conv => lhs;rw [unit_expansion a]
  rw [M.Q_add,M.Q_add,M.Q_scale,M.Q_scale,M.Q_scale]
  rfl
lemma V_dot (e a p) : M.Vd e a p=a ⋆₃ M.gradV e p := by
  conv => lhs;rw [unit_expansion a]
  rw [M.V_add,M.V_add,M.V_scale,M.V_scale,M.V_scale]
  rfl

lemma gradQ_sum (p) : M.gradQ .z p=M.gradQ .x p+M.gradQ .y p :=
  funext fun j => M.Qz (unit j) p
lemma gradV_sum (p) : M.gradV .z p=M.gradV .x p+M.gradV .y p :=
  funext fun j => M.Vz (unit j) p
lemma grad_shear (s : ∀ t, M.Regular t G) (e) : M.vel e ⋆₃ M.gradQ e G=0 :=
  (M.Q_dot _ _ _).symm.trans (s e).1
lemma grad_polar (s : ∀ t, M.Regular t G) (r e) :
    M.vel r ⋆₃ M.gradQ e G + M.vel e ⋆₃ M.gradQ r G=0 := by
  rw [←M.Q_dot,←M.Q_dot,M.polar (fun a => (s a).1)]

omit [CharZero K] in
lemma v2 (e) : (inc K ∘ M.vel e) ⋆₃ (inc K ∘ M.vel e)≠0 := by
  rw [←map_dot];exact (map_ne_zero_iff _ (inc_inj K)).mpr (M.v2_ne e)
omit [CharZero K] in
lemma tri (e) :
    ((inc K ∘ M.vel e) ×₃ (inc K ∘ M.vel e.other)) ⋆₃ (inc K ∘ M.q e)≠0 := by
  rw [←map_cross,←map_dot];exact (map_ne_zero_iff _ (inc_inj K)).mpr (M.triple e)
omit [CharZero K] in
lemma cross_ne :
    det2 (inc K ∘ M.vel .x) (inc K ∘ M.vel .y)≠0 := by
  have t := (map_ne_zero_iff _ (inc_inj K)).mpr (M.determinant .x)
  rw [det2,map_sub,map_mul,map_pow,map_dot,map_dot,map_dot] at t
  exact t

lemma translated (s : ∀ t, M.Regular t G) :
    ∃ Λ : V (Fr K), ∀ e, inc K ∘ M.gradQ e G=(inc K ∘ M.vel e) ×₃ Λ := by
  have a (e) := congrArg (inc K) (M.grad_shear s e)
  have b := congrArg (inc K) (M.grad_polar s .y .x)
  simp only [map_dot,map_zero] at a
  rw [map_add,map_dot,map_dot,map_zero] at b
  obtain ⟨Λ,p,q⟩ := angular_covector (M.v2 .x) M.cross_ne (a .x) (a .y) b
  refine ⟨Λ,?_⟩
  intro e
  cases e
  · exact p
  · exact q
  · rw [M.gradQ_sum,M.vz,map_addv,map_addv,p,q,sum_cross]

lemma isolated (s : ∀ t, M.Regular t G) (h : M.D G=0) {Λ : V (Fr K)}
    (p : ∀ e, inc K ∘ M.gradQ e G=(inc K ∘ M.vel e) ×₃ Λ) (e) :
    ∃ k : Fr K, inc K ∘ M.gradV e G=Λ ×₃ (inc K ∘ M.q e)+k • (inc K ∘ M.vel e) := by
  have a := M.transverse_test s h e
  have b := M.directional_test s h e e.other
  rw [M.dW h,W,M.V_dot,M.V_dot,M.Q_dot] at a
  rw [M.dW h,M.V_dot,M.Q_dot,M.V_dot,M.Q_dot] at b
  have f := congrArg (inc K) a
  have g := congrArg (inc K) b
  simp only [map_mul,map_sub,map_dot,p] at f g
  exact parallel (M.tri e) (M.v2 e) f g

theorem covectors (s : ∀ t, M.Regular t G) (h : M.D G=0) :
    ∃ (Λ : V (Fr K)) (k : Fr K),
      (∀ e, inc K ∘ M.gradQ e G=(inc K ∘ M.vel e) ×₃ Λ) ∧
      ∀ e, inc K ∘ M.gradV e G=Λ ×₃ (inc K ∘ M.q e)+k • (inc K ∘ M.vel e) := by
  obtain ⟨Λ,p⟩ := M.translated s
  obtain ⟨r,a⟩ := M.isolated s h p .x
  obtain ⟨u,b⟩ := M.isolated s h p .y
  obtain ⟨t,c⟩ := M.isolated s h p .z
  have g := c
  rw [M.gradV_sum,M.qz,M.vz,map_addv,map_addv,map_addv] at g
  obtain ⟨rfl,rfl⟩ := parallel_sum M.cross_ne a b g
  refine ⟨Λ,u,p,?_⟩
  intro e
  cases e
  · exact a
  · exact b
  · exact c

#print axioms covectors
end System
end
end Three
