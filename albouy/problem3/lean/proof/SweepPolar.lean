import SweepScale

/-! Two independent changes in the direction of the normal, together
with radial scaling, would leave no possible polynomial restriction. -/
namespace Three.RealPhase.Data.Directions
noncomputable section
open MvPolynomial Restriction
variable {E : Type} [Field E] {φ : Phase →+* E} {S : Set Snapshot}

lemma orthogonal {f : Normals} {t : ℝ} (w : t≠0) (u : f∈cone S)
    {D : Phase → E} (d : Rule φ D) (k : ∀ r, D (sc r)=0)
    (s : ∀ x∈equationsOf S, D x=0) :
    (D ∘ normalXY) ⋆₃ (φ ∘ (scaled t ∘ grad f))=0 := by
  have b : Rule (φ.comp (scaled t)) (D ∘ scaled t) := d.pre _
  have c (r) : (D ∘ scaled t) (C r)=0 := by
    rw [Function.comp_apply,scaled,eval₂Hom_C,k]
  have i : (D ∘ scaled t) ∘ X=φ (sc t) • (D ∘ normalXY) := by
    funext j
    rw [Function.comp_apply,Function.comp_apply,scaled,eval₂Hom_X',Pi.smul_apply,smul_eq_mul,
      d.mul,k,zero_mul,zero_add]
    rfl
  have g := chain b c f
  rw [Function.comp_apply,s _ (u t w),i,mul_dot] at g
  have a : φ (sc t)≠0 := (map_ne_zero (φ.comp sc)).mpr w
  exact (mul_eq_zero.mp g.symm).resolve_left a

lemma volume {b n : V E} {Z : E → E} (d : Law Z) (z : Z ∘ b=0)
    (k : n ⋆₃ n≠0)
    (v : Z ((b ⋆₃ n)*(b ⋆₃ n)/(n ⋆₃ n))=1) :
    (n ×₃ (b ×₃ n)) ⋆₃ (Z ∘ n)≠0 := by
  rw [double_cross,sub_dot,mul_dot,mul_dot,dot_comm n b]
  intro bad
  have e := congrArg Z (div_mul_cancel₀ ((b ⋆₃ n)*(b ⋆₃ n)) k)
  rw [prodD d,v,prodD d,dif_dot d b n,z,zero_dot,zero_add,dif_sq d] at e
  apply k
  have p : (b ⋆₃ n)*(n ⋆₃ (Z ∘ n))=(n ⋆₃ n)*(b ⋆₃ (Z ∘ n)) :=
    (sub_eq_zero.mp bad).symm
  field_simp at e
  have j : (n ⋆₃ n)^2=0 := by linear_combination e - 2*(b ⋆₃ n)*p
  exact (mul_ne_zero k k) (by rwa [sq] at j) |>.elim

lemma spin_normal {m : Data} {D : Phase → Phase} {ω : V ℝ} (a : m.Spin ω D) :
    D ∘ normalXY=(sc ∘ ω) ×₃ normalXY := by
  have g (x) (h : x∈columns) : Moves D 0 (sc ∘ ω) x := by
    rw [Moves,turn,zero_smul,zero_add,a.turns _ h]
  have r := (g Xcol (by simp [columns,Xcol])).wedge a.change.law
    (g Ycol (by simp [columns,Ycol]))
  simpa only [Moves,turn,zero_add,zero_smul,normalXY] using r
end
end Three.RealPhase.Data.Directions
