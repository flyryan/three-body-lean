import VelocityTriangle.Choice

/- A check on both symmetry types at every ordinary time.
The specified three positions and one relative velocity have nonzero determinant.
This also excludes an isolated collinear event on the reflection branch. -/
namespace VelocityTest
open Set Tilt VelocityTriangle
open scoped Matrix
noncomputable section
variable {n x y : V ℝ} {ι : Type} {e : Fin 4 ≃ ι} {b : Bool} {m M : ι → ℝ}
  {q v : ℝ → Four.Row ι ℝ} {I : Set ℝ}

private lemma transverse (a : n ⬝ᵥ n = 1) : ∃ u : V ℝ, n ⨯₃ u ≠ 0 := by
  by_contra! h
  have u := h ![1,0,0]
  have w := h ![0,1,0]
  have f : n = 0 := by
    funext i
    fin_cases i
    · have p := congrFun w 2
      simpa [cross_apply] using p
    · have p := congrFun u 2
      simpa [cross_apply] using p
    · have p := congrFun u 1
      simpa [cross_apply] using p
  simp [f] at a

private lemma swap (u w : V ℝ) : n ⨯₃ u ⬝ᵥ w = -(n ⨯₃ w ⬝ᵥ u) := by
  rw [dotProduct_comm, dotProduct_comm _ u,triple_product_permutation w,
    triple_product_permutation u,← cross_anticomm w u,dotProduct_neg]

private lemma perp (a : n ⬝ᵥ n = 1) (c : n ⨯₃ x ⬝ᵥ y = 0) :
    ∃ w : V ℝ, w ≠ 0 ∧ w ⬝ᵥ n = 0 ∧ w ⬝ᵥ x = 0 ∧ w ⬝ᵥ y = 0 := by
  by_cases i : n ⨯₃ x = 0
  · by_cases j : n ⨯₃ y = 0
    · obtain ⟨u,p⟩ := transverse a
      exact ⟨_,p,by rw [dotProduct_comm,dot_self_cross],by rw [swap,i,zero_dotProduct,neg_zero],
        by rw [swap,j,zero_dotProduct,neg_zero]⟩
    · exact ⟨_,j,by rw [dotProduct_comm,dot_self_cross],by rw [swap,c,neg_zero],
        by rw [dotProduct_comm,dot_cross_self]⟩
  exact ⟨_,i,by rw [dotProduct_comm,dot_self_cross],by rw [dotProduct_comm,dot_cross_self],c⟩

private lemma all_normal {a : Four.Row ι ℝ} {π : Equiv.Perm ι} {w : V ℝ}
    (g : π (e 0)=if b then e 1 else e 0) (h : π (e 3)=e 2)
    (i : a (e 1)-a (e 0) = ((a (e 1)-a (e 0)) ⬝ᵥ n) • n)
    (l : Four.Linked π n b a) (m : w ⬝ᵥ n=0) (u : w ⬝ᵥ (a (e 2)-a (e 0))=0) :
    ∀ j, w ⬝ᵥ (a j-a (e 0))=0 := by
  have k : w ⬝ᵥ (a (e 1)-a (e 0))=0 := by
    rw [i,dotProduct_smul,m,smul_zero]
  intro j
  obtain ⟨j,rfl⟩:=e.surjective j
  fin_cases j
  · simp
  · exact k
  · exact u
  · have s:=l (e 3) (e 0)
    rw [h,g] at s
    change w ⬝ᵥ (a (e 3)-a (e 0))=0
    rw [s]
    rw [dotProduct_sub] at k u
    cases b <;> simp [move,mirror,dotProduct_sub,dotProduct_smul,m,
      sub_eq_zero.mp k,sub_eq_zero.mp u]

theorem always [Fintype ι] (a : Four.Physical M I q v)
    (u : ¬Four.Plane I q) (t : Mode m e b I q v) {r : ℝ} (j : r ∈ I) :
    ((q r (e 1)-q r (e 0)) ⨯₃ (q r (e 2)-q r (e 0))) ⬝ᵥ (v r (e 2)-v r (e 0)) ≠ 0 := by
  obtain ⟨π,n,_,_,k,l,g,h,p,z⟩ := t.action
  obtain ⟨c,d⟩:=z r j
  have f:=(reverse_edge p e k l g h c).1
  have f':=(reverse_edge p e k l g h d).1
  have w := sub_ne_zero.mpr (a.apart r j (e 1) (e 0) (e.injective.ne (by decide : (1:Fin 4)≠0)))
  have y : (q r (e 1)-q r (e 0)) ⬝ᵥ n ≠ 0 := fun s=>w (by rw [f,s,zero_smul])
  intro i
  rw [f,map_smul crossProduct,LinearMap.smul_apply,smul_dotProduct,smul_eq_mul] at i
  obtain ⟨o,b',m',i',j'⟩:=perp p ((mul_eq_zero.mp i).resolve_left y)
  exact u (a.plane j b' (all_normal g l f c m' i') (all_normal g l f' d m' j'))

theorem from_limits [Fintype ι] [DecidableEq ι]
    {r : Four.Row ι ℝ} {G T : ℝ} (g : 0<G) (mass : ∀ i, 0<m i)
    (s : r (e 1)=r (e 0))
    (u : (r (e 2)-r (e 0)) ⨯₃ (r (e 3)-r (e 0))≠0)
    (a : Future (fun i => G*m i) T q v r) {t : ℝ} (p : T<t) :
    ((q t (e 1)-q t (e 0)) ⨯₃ (q t (e 2)-q t (e 0))) ⬝ᵥ (v t (e 2)-v t (e 0)) ≠ 0 := by
  obtain ⟨b,m',_⟩:=a.identify e g mass r s u
  exact always a.physical a.changes m' p

#print axioms always
#print axioms from_limits
end
end VelocityTest
