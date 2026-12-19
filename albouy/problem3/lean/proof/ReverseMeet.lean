import ConeUnits

/-! The free line at a divisor of the kinetic cone. Fix velocity and
vary position. This removes the kinetic equation from the tangent test.
The two-time test then works in reciprocal time. -/
namespace Three
noncomputable section
open Polynomial
variable {F : Type} [Field F] {x y u w g h : V F} {t s b c : F}

lemma backward_root (nt : t≠0) (r : lengthAt x u t=0) : lengthAt u x t⁻¹=0 := by
  have e : u+t⁻¹ • x=t⁻¹ • (x+t • u) := by
    rw [smul_add,inv_smul_smul₀ nt,add_comm]
  unfold lengthAt at *
  rw [e,mul_dot,dot_mul,r,mul_zero,mul_zero]

lemma good_cross (v : Good x u) : u ×₃ x≠0 := by
  intro z
  have h := cross_sq u x
  rw [z,zero_dot,dot_comm u x] at h
  exact v.2.2 (by linear_combination h)

lemma normal_parallel (v : Good x u) (r : u ×₃ w=0)
    (e : normalAt u w x y t b=normalAt u w x y s c) : b=c := by
  have l := congrArg (fun z => u ×₃ z) e
  simp only [normalAt,cross_sum,cross_scaled,r,cross_self,smul_zero,add_zero] at l
  obtain ⟨i,k⟩ := exists_coord (good_cross v)
  exact mul_right_cancel₀ k (show b*(u ×₃ x) i=c*(u ×₃ x) i from congrFun (add_left_cancel l) i)

variable [CharZero F]

lemma reverse_two (v : Good x u) (k : w+b • u≠0) (a : Tangents u w x y g h b c)
    (nt : t≠0) (ns : s≠0) (ne : t≠s) (et : lengthAt x u t=0) (es : lengthAt x u s=0)
    (rt : lengthAt (y+b • x) (w+b • u) t=0)
    (rs : lengthAt (y+c • x) (w+c • u) s=0) : False := by
  have nt' := inv_ne_zero nt
  have ns' := inv_ne_zero ns
  have et' := backward_root nt et
  have es' := backward_root ns es
  have rt' := backward_root nt rt
  have rs' := backward_root ns rs
  by_cases p : u ×₃ w≠0
  · exact two_meetings p k v.1 a nt' ns' (inv_injective.ne ne) et' es' rt' rs'
  have mode (d : V F) (hd : h ⋆₃ d=0) :
      ∃ J : Jet F, J.vec (normalAt u w x y t⁻¹ b) d ∧ J.vec (normalAt u w x y s⁻¹ c) d := by
    obtain ⟨J,hu,hw,hx,hy,hb,hc⟩ := a 0 d (by simp [hd])
    obtain ⟨P,ep,pt⟩ := frozen J hu hx v.1 et'
    obtain ⟨Q,eq,qs⟩ := frozen P (fun i => ep _ _ (hu i)) (fun i => ep _ _ (hx i)) v.1 es'
    have into (i j : F) (e : J.atPair i j) : Q.fractions.atPair i j :=
      Q.intoFrac (eq _ _ (ep _ _ e))
    refine ⟨Q.fractions,?_,?_⟩
    · exact Q.fractions.normal (fun i => into _ _ (hu i)) (fun i => into _ _ (hw i))
        (fun i => into _ _ (hx i)) (fun i => into _ _ (hy i))
        (Q.cinv (eq _ _ pt)) (into _ _ hb)
    · exact Q.fractions.normal (fun i => into _ _ (hu i)) (fun i => into _ _ (hw i))
        (fun i => into _ _ (hx i)) (fun i => into _ _ (hy i))
        (Q.cinv qs) (into _ _ hc)
  obtain ⟨_,e⟩ := two_null (normal_zero nt' rt') (normal_zero ns' rs') mode
  have z := normal_parallel v (not_not.mp p) e
  subst c
  rw [normalAt,normalAt,inv_inv,inv_inv] at e
  obtain ⟨i,q⟩ := exists_coord k
  exact ne (mul_right_cancel₀ q (show t*(w+b • u) i=s*(w+b • u) i from congrFun (add_left_cancel e) i))

lemma reverse_obstruction [IsAlgClosed F] {r : F[X]} {J : Jet F}
    (v : Good x u) (hx : J.vec x u) (hu : J.vec u 0) (mr : r∈J.lines)
    (capture : ∀ t : F, r.eval t=0 → ∃ b : F,
      (∀ K : Jet F, K.atPair b 0) ∧ w+b • u≠0 ∧ lengthAt (y+b • x) (w+b • u) t=0)
    (plane : Plane u w x y g h) {z : F} (mz : z∈J.ratios) (eq : x ⋆₃ x * r.eval 0=z*z) :
    False := by
  obtain ⟨a,d,nd,ee⟩ := J.square_on_line (J.lines.mul_mem (qmem J hx hu) mr) mz
    (by rw [eval_mul,qzero,eq])
  have both (t : F) (et : lengthAt x u t=0) :=
    capture t (root_odd ((qeval x u t).trans et) (qsimple v et) nd ee)
  obtain ⟨t,s,nt,ns,ne,et,es⟩ := qroots v
  obtain ⟨b,hb,nb,eb⟩ := both t et
  obtain ⟨c,hc,_,ec⟩ := both s es
  refine reverse_two v nb (g:=g) (h:=h) ?_ nt ns ne et es eb ec
  intro du dw e
  obtain ⟨L,p,q,r,f⟩ := plane du dw e
  exact ⟨L,p,q,r,f,hb L,hc L⟩
#print axioms reverse_obstruction
end
end Three
