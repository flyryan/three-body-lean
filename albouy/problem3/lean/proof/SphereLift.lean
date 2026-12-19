import SphereLine

/-! Lift either an entire zero-angular target or the difference between two velocities. -/
namespace Three.Sphere
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {E : Type} [Field E] {φ : Phase →+* E} {Z D F : E → E}
  {g : ℝ →+* E} {Q U V₁ W A : Idx → E} {a b : E}
  {u : Triple} {κ : Link (φ.comp sc) (RingHom.id ℝ)}


lemma pointLink (d : Ruler.At m h ℓ S φ) (i : r∈S) :
    ∃ l : Link (φ.comp sc) (RingHom.id ℝ),
      l.vec (φ ∘ position) r.1.pair ∧ l.vec (φ ∘ velocity) r.2.pair := by
  have k : RingHom.ker φ≤RingHom.ker (observe (relative r)) := by
    rw [d.kernel]
    exact Family.vanishes i
  let l := Link.ofShare k (Oval.coefficients φ (d.valid _ i))
  refine ⟨l,?_,pairVel φ (d.valid _ i)⟩
  rw [←read_q (d.valid _ i)]
  exact Together.same _ _ _

lemma Fits.lift (e : Fits m x y) (b : κ.vec (φ ∘ position) x) :
    ∃ U, spin m (φ.comp sc) (φ ∘ position) U=0 ∧ κ.vec U y := by
  obtain ⟨a,z,c,d,s,rfl⟩ := e
  refine ⟨_,?_,mapMix κ b a z c d⟩
  rw [momentum]
  have f : skew m (φ.comp sc) ((φ.comp sc) a) ((φ.comp sc) z) ((φ.comp sc) c) ((φ.comp sc) d)=0 := by
    have y := congrArg (φ.comp sc) s
    simp only [skew,RingHom.id_apply,map_add,map_mul,map_sub,map_zero] at y ⊢
    exact y
  rw [f,zero_smul]

lemma lift (d : Ruler.At m h ℓ S φ) (p : κ.vec (φ ∘ position) x)
    (i : κ.vec (φ ∘ velocity) y)
    (s : Fits m x (v.pair-y) ∨ ℓ=0 ∧ Fits m x v.pair) :
    ∃ W, spin m (φ.comp sc) (φ ∘ position) W=0 ∧ κ.vec W (v.pair-y) := by
  rcases s with e|⟨rfl,e⟩
  · exact e.lift p
  obtain ⟨_,b,j⟩ := e.lift p
  have u : spin m (φ.comp sc) (φ ∘ position) (φ ∘ velocity)=0 := by
    have h := d.value
    rw [smul_zero] at h
    exact h.trans (funext fun _ => (φ.comp sc).map_zero)
  exact ⟨_,by rw [spinSub,b,u,sub_zero],κ.difference j i⟩

end
end Three.Sphere
