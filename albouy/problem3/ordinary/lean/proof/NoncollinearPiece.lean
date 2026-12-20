import CollinearTilt

/-! A real component of height at most five cannot consist of lineups.
A collinear snapshot alone does not determine its supporting plane. -/
namespace Three.RealPhase.Data.Restriction
noncomputable section
open MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {P : Ideal Phase} {S : Set Snapshot}

lemma arm_fixed {e : V Phase} (k : fixed m e) : fixed m (arm Xcol Ycol e) := by
  intro x y
  have d := m.impulse_law x y
  rw [arm,dif_smul d,k x y,dif_dot d,fixed_x x y,fixed_y x y,zero_dot,dot_zero,
    zero_add,zero_smul,smul_zero,zero_add]

lemma leg_fixed {e : V Phase} (k : fixed m e) : fixed m (leg Xcol e) := by
  intro x y
  have d := m.impulse_law x y
  rw [leg,dif_smul d,k x y,d.neg,dif_dot d,fixed_x x y,zero_dot,dot_zero,
    zero_add,neg_zero,zero_smul,smul_zero,zero_add]

lemma read_area {r : Snapshot} (v : m.Valid r) :
    observe (relative r) ∘ normalXY=area r := by
  have e : observe (relative r)=atState (r.1.admissible.mpr v.1) r.2.pair := sample_eq _ _
  rw [e,normalXY,map_cross,Xcol,Ycol,at_q,at_q,Triple.ex,Triple.ey,area]

lemma map_zero_vec {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) :
    φ ∘ (0:V A)=0 := funext fun _ => map_zero _

lemma elem_normal (i) : C (pos ((Xd ×₃ Yd) i))=normalXY i := by
  have u : embedQ ∘ (Xd ×₃ Yd)=normalXY := by rw [map_cross];rfl
  exact congrFun u i

lemma impulse_on_line {r : Snapshot} (v : m.Valid r) (u : area r=0)
    (ℓ : V ℝ) (i : Fin 3) (e : V Phase) :
    observe (relative r)
      (m.impulse (arm Xcol Ycol e) (leg Xcol e) (m.errL ℓ i))=0 := by
  let φ := observe (relative r)
  have z : (φ ∘ Xcol) ×₃ (φ ∘ Ycol)=0 := by rw [←map_cross];exact (read_area v).trans u
  have t := m.jShift (arm Xcol Ycol e) (leg Xcol e) ℓ
  have g := congrArg (fun a => φ ∘ a) t
  simp only [map_addv,map_cross,arm,leg,smap,map_dot,map_neg] at g
  exact congrFun (g.trans (tilt _ _ _ z)) i

theorem noncollinear (s : S ⊆ m.shell h ℓ) (p : P∈(equationsOf S).minimalPrimes)
    (u : m.Persists S) (k : P.height≤5) : ∃ r∈piece S P, area r≠0 := by
  by_contra! line
  have ok : ∀ r∈S, m.Valid r := fun _ g => (s g).1
  have g : m.Invariant P := stable_prime sc m.law (invariant_set ok u) p
  have n (i) : normalXY i∈P := by
    rw [←piece_equations p]
    rintro _ ⟨r,v,rfl⟩
    exact congrFun ((read_area (ok r v.1)).trans (line r v)) i
  have z : ¬Horizontal P := by
    intro a
    have y : Xd ×₃ Yd=0 := by
      funext i
      have w : pos ((Xd ×₃ Yd) i)=0 := by
        by_contra t
        exact a _ t (by rw [elem_normal];exact n i)
      apply pos_inj
      rw [Pi.zero_apply,map_zero];exact congrArg Subtype.val w
    exact noncol y
  have q : Low m h ℓ P := ⟨p.1.1,k,(level_below s).trans p.1.2,z⟩
  obtain ⟨i,j,out⟩ := two_axes p.1.1
  let e : V Phase := unit i
  have b (l) : m.impulse (arm Xcol Ycol e) (leg Xcol e) (m.errL ℓ l)∈P := by
    rw [←piece_equations p]
    rintro _ ⟨r,v,rfl⟩
    exact impulse_on_line (ok r v.1) (line r v) ℓ l e
  have t (l) : swing m.c11 m.c12 m.c22 Xcol Ycol e l∈P := by
    rw [←normal_step m e,Function.comp_apply,Function.comp_apply,←elem_normal]
    exact allowed q p ok (g _ (by rw [elem_normal];exact n l)) (arm_fixed (fixed_unit _))
      (leg_fixed (fixed_unit _)) b
  apply out
  rw [←piece_equations p]
  rintro _ ⟨r,v,rfl⟩
  let φ := observe (relative r)
  have u0 : (φ ∘ Xcol) ×₃ (φ ∘ Ycol)=0 := by
    rw [←map_cross];exact (read_area (ok _ v.1)).trans (line r v)
  have a : φ ∘ Xcol≠0 := by
    intro w
    have l := x_sq_unit.map φ
    rw [map_dot,w,zero_dot] at l
    exact l.ne_zero rfl
  have c : φ ∘ swing m.c11 m.c12 m.c22 Xcol Ycol e=0 := funext fun l => v.2 (t l)
  have d := swing_eval m Xcol Ycol e (ok _ v.1)
  have w := swing_zero m a u0 (d.symm.trans c)
  rw [←map_cross] at w
  exact congrFun w j

#print axioms noncollinear
end
end Three.RealPhase.Data.Restriction
