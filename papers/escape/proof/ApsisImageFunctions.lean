import ApsisPortFinal

/-! Polynomial functions of one reading and the meaning of real algebraicity. -/
namespace Three.ApsisImage
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler ApsisEnergy Filter Topology ApsisSheet ApsisView MvPolynomial
variable {m : Data} {t h k R a d u : ℝ} {I : Set ℝ} {p v : ℝ→Triple} {s : ℝ}
  {ℓ H A B X Y U W N L : V ℝ} {r b : Snapshot} {S T : Set Snapshot} {D F G : V ℝ→ℝ} {R₁ R₂ : V ℝ→V ℝ} {E : Set (V ℝ)}


def form (F : V ℝ→ℝ) := ∃ p:MvPolynomial (Fin 3) ℝ, ∀ x,eval x p=F x

def closed (E : Set (V ℝ)) :=
  ∀ x,(∀ F,form F→(∀ y∈E,F y=0)→F x=0)→x∈E

lemma form.const (c:ℝ) : form (fun _=>c) := ⟨C c,fun _=>eval_C c⟩

lemma form.coord (i : Fin 3) : form (fun x=>x i) := ⟨MvPolynomial.X i,fun _=>eval_X i⟩

lemma form.add (u : form F) (v : form G) : form (fun x=>F x+G x) := by
  obtain ⟨p,a⟩:=u
  obtain ⟨q,b⟩:=v
  exact ⟨p+q,fun x=>by rw [map_add,a,b]⟩

lemma form.mul (u : form F) (v : form G) : form (fun x=>F x*G x) := by
  obtain ⟨p,a⟩:=u
  obtain ⟨q,b⟩:=v
  exact ⟨p*q,fun x=>by rw [map_mul,a,b]⟩

lemma form.pow (u : form F) (n:ℕ) : form (fun x=>F x^n) := by
  obtain ⟨p,a⟩:=u
  exact ⟨p^n,fun x=>by rw [map_pow,a]⟩

lemma form.dot (P : V ℝ) : form (fun x=>P ⋆₃ x) :=
  (((form.const _).mul (form.coord 0)).add ((form.const _).mul (form.coord 1))).add
    ((form.const _).mul (form.coord 2))

lemma form.den (k:ℝ) (N : V ℝ) : form (fun x=>denom k x N) :=
  (form.const k).add (form.dot N)

theorem closed.extrapolate (q : closed E) {z:ℝ→V ℝ} (r : ApsisPort.triple z)
    (v : ∀ᶠ s in 𝓝 (0:ℝ),z s∈E) : z 1∈E := by
  apply q
  rintro F ⟨p,g⟩ b
  rw [←g]
  apply (ApsisPort.test r p).vanish
  filter_upwards [v] with s hs
  rw [g,b _ hs]

end
end Three.ApsisImage
