import DoubleLocal

/-! The two slots in ordinary body coordinates. No quotient ring,
formal choice of root, or change of time appears in the observations. -/
namespace Three.DoubleCartesian
noncomputable section
open RealPhase DoubleCode DoubleOrbit Outward.Example MvPolynomial
open Filter Topology Set

abbrev Axis := Bool × Fin 3 × Fin 3
abbrev Letter := Axis ⊕ Bool × Edge
abbrev Vars (α : Type) := Option (Fin 2 × α)

def body (r : Snapshot) (a : Axis) : ℝ :=
  let z := if a.1 then r.2 else r.1
  ![z.a,z.b,z.c] a.2.1 a.2.2

def lifted (r : Snapshot) : Letter → ℝ
  | .inl a => body r a
  | .inr (b,e) => if b then (RealPhase.dist r.1.pair e)⁻¹ else RealPhase.dist r.1.pair e

def values {α : Type} (read : Snapshot → α → ℝ) (t : ℝ) (r : Fin 2 → Snapshot) :
    Vars α → ℝ
  | none => t
  | some (d,j) => read (r d) j

def gap (d : Fin 2) (b : Bool) (i : Idx) : Code :=
  X (some (d,if b then .inr (.inl i) else .inl i))

def coordinate (d : Fin 2) (a : Axis) : Code :=
  let x := gap d a.1 (.inl a.2.2)
  let y := gap d a.1 (.inr a.2.2)
  let u := -(C m.mass⁻¹ * (C (m.m₂+m.m₃)*x+C m.m₃*y))
  ![u,u+x,u+x+y] a.2.1

def code : Vars Letter → Code
  | none => X none
  | some (d,.inl a) => coordinate d a
  | some (d,.inr (b,e)) => X (some (d,.inr (.inr (if b then .inr (nix e) else .inl (nix e)))))

variable {r : Fin 2 → Snapshot} {t : ℝ} {I : Set ℝ} {p w : ℝ → Triple}

lemma component (h : FastGrid.On level r) (d : Fin 2) (j : Symbols) :
    Sampled.point t r (X (some (d,j)))=TailPair.scalar (relative (r d)) j := by
  rw [TailPair.scalar_eq (z:=relative (r d)) ((r d).1.admissible.mpr (h d).1.1) j,
    Sampled.point,eval_X]
  rfl

lemma centered (h : FastGrid.On level r) (d : Fin 2) (a : Axis) :
    Sampled.point t r (coordinate d a)=body (r d) a := by
  let z := if a.1 then (r d).2 else (r d).1
  have c : m.Centered z := by
    unfold z
    split
    · exact (h d).1.2.2
    exact (h d).1.2.1
  have k (i : Idx) : Sampled.point t r (gap d a.1 i)=z.pair i := by
    rw [gap,component h]
    unfold z
    split <;> rfl
  change _ = ![z.a,z.b,z.c] a.2.1 a.2.2
  have e := congrArg (fun u : Triple => ![u.a,u.b,u.c] a.2.1 a.2.2) (m.centered_body c)
  apply Eq.trans _ e
  unfold coordinate
  generalize a.2.1=i
  unfold Sampled.point at k ⊢
  fin_cases i <;> simp [k,Data.body,at_x,at_y] <;> ring

lemma letter (h : FastGrid.On level r) (j : Vars Letter) :
    Sampled.point t r (code j)=values lifted t r j := by
  rcases j with _|⟨d,a|⟨b,e⟩⟩
  · exact eval_X _
  · exact centered h d a
  rw [code,component h]
  cases b <;> simp [TailPair.scalar,values,lifted,relative,ix_nix]

lemma evaluate (h : FastGrid.On level r) (f : MvPolynomial (Vars Letter) ℝ) :
    Sampled.point t r (eval₂Hom C code f)=eval (values lifted t r) f := by
  induction f using MvPolynomial.induction_on with
  | C x => rw [eval₂Hom_C,Sampled.point,eval_C,eval_C]
  | add a b k l => rw [map_add,map_add,k,l,map_add]
  | mul_X a j k => rw [map_mul,map_mul,k,eval₂Hom_X',letter h,map_mul,eval_X]

end
end Three.DoubleCartesian
