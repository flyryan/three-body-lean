import DoubleCartesian

/-! Fixed-origin doubling for the rational spatial launch. -/
namespace Three.Doubling
noncomputable section
open RealPhase DoubleCartesian DoubleOrbit DoubleLocal Outward.Example
open Filter Topology Set MvPolynomial
variable {I : Set ℝ} {p w : ℝ → Triple}

def Full (p w : ℝ → Triple) {α : Type} (read : Snapshot → α → ℝ) :=
  ∀ f : MvPolynomial (Vars α) ℝ,
    (∀ᶠ t in 𝓝 (0:ℝ),eval (values read t (pair p w t)) f=0) ↔
      ∀ t (r : Fin 2 → Snapshot), (∀ j,r j∈level) → eval (values read t r) f=0

/-- The origin and both dates are fixed. The independent states carry
the actual positive lengths and their reciprocals. -/
theorem positive (c : m.CartesianMotion I p w) (i : 0∈I) (x : p 0=P) (y : w 0=V₀) :
    Full p w lifted := by
  intro f
  have eq := exact_ideal c i x y (eval₂Hom C code f)
  have near : ∀ᶠ t in 𝓝 (0:ℝ), FastGrid.On level (pair p w t) := by
    filter_upwards [(Sampled.times_open c.op).mem_nhds (Sampled.zero_mem i rates)] with t a
    rw [←readings]
    exact (FastGrid.sample c (stays c i x y) 0 rates).stays t a
  constructor
  · intro h t r j
    rw [←evaluate j]
    apply eq.mp _ t r j
    filter_upwards [h,near] with s a b
    rwa [evaluate b]
  intro h
  have l := eq.mpr (fun t r a => by rw [evaluate a];exact h t r a)
  filter_upwards [l,near] with s a b
  rwa [evaluate b] at a

def includeBody : Vars Axis → Vars Letter
  | none => none
  | some (d,j) => some (d,.inl j)

/-- All eighteen Cartesian coordinates per slot, with one time variable. -/
theorem cartesian (c : m.CartesianMotion I p w) (i : 0∈I) (x : p 0=P) (y : w 0=V₀) :
    Full p w body := by
  intro f
  have a (t : ℝ) (r : Fin 2 → Snapshot) :
      eval (values lifted t r) (rename includeBody f)=eval (values body t r) f := by
    rw [eval_rename]
    have e : values lifted t r ∘ includeBody = values body t r := by
      funext j
      rcases j with _|⟨d,j⟩ <;> rfl
    rw [e]
  simpa only [a] using positive c i x y (rename includeBody f)

/-- A single motion chosen before every polynomial, with no existence,
future escape, or determining hypothesis. -/
theorem realized :
    ∃ I p w, m.CartesianMotion I p w ∧ Ici 0 ⊆ I ∧ p 0=P ∧ w 0=V₀ ∧
      equationsOf (Data.Trace.arc I p w)=equationsOf level ∧ Full p w body ∧ Full p w lifted := by
  obtain ⟨I,p,w,c,k,x,y,_,h,_⟩ := Outward.Example.realized
  exact ⟨I,p,w,c,k,x,y,h,cartesian c (k self_mem_Ici) x y,positive c (k self_mem_Ici) x y⟩

end
end Three.Doubling
