import TiltMoves

/-! If there is only one relation on positions, an orientation equation
already forces invariance of that relation under all changes of columns. -/
namespace Three.RealPhase.Data.Tilt
noncomputable section
open Restriction Symmetry MvPolynomial Directions
variable {S : Set Snapshot} {m : Data} {D : R → R} {F : Normals}

def radialPart (F : Normals) := (X:V Normals) ⋆₃ grad F
def vanishes (S : Set Snapshot) (F : Normals) :=
  ∀ r∈S, ∀ t : ℝ, eval (t • area r) F=0

lemma radial_closed (u : vanishes S F) : vanishes S (radialPart F) := by
  intro r k t
  rw [radialPart,map_dot,show eval (t • area r) ∘ X=t • area r from funext fun _ => eval_X _,
    mul_dot]
  by_cases b : t=0
  · rw [b,zero_mul]
  rw [slope_zero b (fun _ _ => u r k _),mul_zero]

lemma change_area (d : Law D) (c : ∀ a, D (C a)=0) {s : ℝ}
    (n : D ∘ (Xd ×₃ Yd)=(C s : R) • (Xd ×₃ Yd)) (F : Normals) :
    D (atArea F)=C s * atArea (radialPart F) := by
  have k : Rule atArea (D ∘ atArea) := d.pre atArea
  have f (r) : (D ∘ atArea) (C r)=0 := by rw [Function.comp_apply,atArea,eval₂Hom_C,c]
  have e : atArea ∘ X=Xd ×₃ Yd := funext fun _ => eval₂Hom_X' _ _ _
  have g := chain k f F
  rw [Function.comp_assoc,e,n,mul_dot] at g
  rw [radialPart,map_dot,e]
  exact g

lemma stable_area (a : ∀ r∈S, m.Valid r) (u : vanishes S F)
    (d : Law D) (c : ∀ a, D (C a)=0) {s : ℝ}
    (n : D ∘ (Xd ×₃ Yd)=(C s : R) • (Xd ×₃ Yd)) :
    atArea F∈core d (projection (equationsOf S)) := by
  intro j
  induction j generalizing F with
  | zero =>
    change embedQ (atArea F)∈equationsOf S
    rintro _ ⟨r,k,rfl⟩
    rw [applyQ (a _ k),pair_eq,eval_area]
    simpa only [one_smul,area] using u r k 1
  | succ j ih =>
    have v (l : ℕ) (p : R) : D^[l] (C s*p)=C s*D^[l] p := by
      induction l with
      | zero => rfl
      | succ l w =>
        rw [Function.iterate_succ_apply',w,prodD d,c,zero_mul,zero_add,Function.iterate_succ_apply']
    rw [Function.iterate_succ_apply,change_area d c n,v]
    exact Ideal.mul_mem_left _ _ (ih (radial_closed u))

lemma forced {J : Ideal R} (p : J.IsPrime) (t : J.height≤1)
    (d : Law D) {f : R} (u : f∈core d J) (n : f≠0) : Maintains D J := by
  intro x h
  by_contra b
  have z := core_prime (C : ℝ →+* R) d p
  have j : (core d J).height+1≤J.height :=
    Ideal.height_add_one_le_of_lt_of_isPrime (proper_core d h b)
  have l : (core d J).height≤0 := (ENat.add_le_add_iff_right (by simp)).mp
    (le_trans j (by rw [zero_add];exact t))
  have r := Ideal.height_eq_zero_iff_eq_bot.mp (le_antisymm l bot_le)
  rw [r,Ideal.mem_bot] at u
  exact n u

lemma action (v : ∀ r∈S, m.Valid r) (p : (equationsOf S).IsPrime)
    (t : (projection (equationsOf S)).height≤1) (w : planeRelation S)
    (d : Law D) (c : ∀ a, D (C a)=0) {s : ℝ}
    (n : D ∘ (Xd ×₃ Yd)=(C s : R) • (Xd ×₃ Yd)) :
    Maintains D (projection (equationsOf S)) := by
  obtain ⟨F,i,h⟩ := w
  exact forced (Ideal.comap_isPrime embedQ (equationsOf S)) t d
    (stable_area v (F:=F) h d c n) (area_nz i)

lemma all_low {a b c e : ℝ} (v : ∀ r∈S, m.Valid r) (p : (equationsOf S).IsPrime)
    (t : (projection (equationsOf S)).height≤1) (w : planeRelation S) :
    Restriction.Holds (projection (equationsOf S)) a b c e := by
  let U : V R := (C a : R) • Xd+(C b : R) • Yd
  let V' : V R := (C c : R) • Xd+(C e : R) • Yd
  let A := derivVec (pack U V')
  have d : Law A := deriv_law _
  have x : A ∘ Xd=U := funext fun i => derivVec_X (pack U V') (Sum.inl i)
  have y : A ∘ Yd=V' := funext fun i => derivVec_X (pack U V') (Sum.inr i)
  have g : A ∘ (Xd ×₃ Yd)=(C (a+e) : R) • (Xd ×₃ Yd) := by
    rw [dif_cross d,x,y]
    simp only [U,V',sum_cross,cross_sum,scaled_cross,cross_scaled,cross_self,smul_zero,
      add_zero,zero_add,map_add,add_smul]
  have k := action v p t w d (derivVec_C (pack U V')) g
  exact ⟨A,d,derivVec_C (pack U V'),k,fun i => congrFun x i,fun i => congrFun y i⟩
end
end Three.RealPhase.Data.Tilt
