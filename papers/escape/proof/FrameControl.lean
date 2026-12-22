import FrameRead

/-! Fixing the six position coordinates and two scalar momentum
coordinates leaves no infinitesimal freedom in a regular angular chart. -/
namespace Three.RealPhase.Data.Frame
noncomputable section
open MvPolynomial

lemma resolve {F : Type} [Field F] {x y u w a b : V F}
    (l : x ×₃ a + y ×₃ b=0) (t : u ⋆₃ a+w ⋆₃ b=0)
    (h : (x ×₃ y) ⋆₃ (x ×₃ y) ≠ 0) (e : w ⋆₃ y ≠ 0)
    (r : x ⋆₃ a=0) (s : y ⋆₃ a=0) : a=0 ∧ b=0 := by
  have z := congrArg (fun v : V F => y ⋆₃ v) l
  simp only [dot_add,dot_cycle y x,dot_cycle y y,cross_self,zero_dot,add_zero,dot_zero] at z
  have p : a=0 := by
    apply perp_zero h r s
    rw [cross_flip y x] at z
    simp only [dot3,Pi.neg_apply] at z ⊢
    linear_combination -z
  rw [p,cross_zero,zero_add] at l
  rw [p,dot_zero,zero_add] at t
  have g := double_cross w y b
  rw [l,cross_zero,t,zero_smul,zero_sub,eq_neg_iff_add_eq_zero,zero_add] at g
  exact ⟨p,(smul_eq_zero.mp g).resolve_left e⟩

def levelSet (m : Data) (h : ℝ) (ℓ : V ℝ) :=
  insert (m.H-sc h) (m.fixedVector ℓ)

variable {m : Data} {h : ℝ} {ℓ : V ℝ} {n : ℕ}
def params (v : Fin n → Phase) : MvPolynomial (Fin n) ℝ →+* Phase := eval₂Hom sc v

def reads (m : Data) (v : Fin n → Phase) (R : Set Phase) : Prop :=
  ∀ {F : Type} [Field F] {j : Phase →+* F} {Z : Phase → F}, Rule j Z →
    (∀ c, Z (sc c)=0) → (∀ i, Z (v i)=0) → (∀ r∈R, Z r=0) →
    Z ∘ Xcol=0 ∧ Z ∘ Ycol=0 ∧ Z (az m)=0 ∧ Z (bz m)=0

lemma controls {E : Type} [Field E] {φ : Phase →+* E} {R : Set Phase} {v : Fin n → Phase}
    (r : φ area2≠0) (e : φ radialY≠0) (a : levelSet m h ℓ ⊆ R)
    (b : reads m v R) : Controls (params v) R φ := by
  intro F _ _ j Z d sub fr fixR
  have nz (f) (t : φ f≠0) : j f≠0 := fun g => t (sub (show f ∈ RingHom.ker j from g))
  have c (s) : Z (sc s)=0 := by
    have t := fr (C s)
    rwa [params,eval₂Hom_C] at t
  have v0 (i) : Z (v i)=0 := by
    have t := fr (X i)
    simpa [params] using t
  obtain ⟨xx,yy,u,w⟩ := b d c v0 fixR
  have q (i) : Z (position i)=0 := by
    cases i with | inl i => exact congrFun xx i | inr i => exact congrFun yy i
  have T := fixR (m.H-sc h) (a (Set.mem_insert _ _))
  rw [d.sub,c,sub_zero,m.variation_H d c q] at T
  have Lz : Z ∘ m.L=0 := by
    funext i
    have k := fixR _ (a (Set.mem_insert_of_mem _
      (show m.L i-sc (ℓ i)∈m.fixedVector ℓ from Set.mem_range_self i)))
    rw [d.sub,c,sub_zero] at k
    exact k
  rw [m.variation_L d q] at Lz
  have k := nz _ r
  have o := nz _ e
  rw [area2,map_dot,normalXY,map_cross] at k
  rw [radialY,map_dot] at o
  rw [az,d.dot3d,xx,zero_dot,zero_add] at u
  rw [bz,d.dot3d,yy,zero_dot,zero_add] at w
  obtain ⟨p1,p2⟩ := resolve Lz T k o u w
  have A := m.dve_one d c
  have B := m.dve_two d c
  rw [p1,p2,smul_zero,smul_zero,sub_zero] at A B
  apply determined d c q
  rintro (i|i)
  · exact congrFun A i
  · exact congrFun B i

theorem bound {S : Set Snapshot} {R : Set Phase} {v : Fin n → Phase}
    (ok : S ⊆ m.shell h ℓ) (e : R ⊆ (equationsOf S : Set Phase))
    (a : levelSet m h ℓ ⊆ R) (b : reads m v R) (t : realizes (params v) (work S)) :
    ∃ P∈(Ideal.span R).minimalPrimes, equationsOf S≤P := by
  have va : ∀ r∈S, m.Valid r := fun _ k => (ok k).1
  obtain ⟨F,_,φ,j⟩ := genericOn t (fun _ k => m.apart_set va _ k.1)
  have sub : equationsOf S≤RingHom.ker φ := fun f hf => j.zero f (fun _ k => hf _ k.1)
  have u : Controls (params v) R φ := controls (j.nonzero _ (fun _ g => g.2.1)) (j.nonzero _ (fun _ g => g.2.2)) a b
  exact ⟨_,u.minimal sc j.free (fun _ k => sub (e k)),sub⟩

end
end Three.RealPhase.Data.Frame
