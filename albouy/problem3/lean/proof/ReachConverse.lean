import ReachFinite

/-! The finite equations define the greatest preserved subset subject to the chosen position tests. -/
namespace Three.Reach
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {u : Triple} {e : V ℝ} {σ : Edge → ℝ} {J : V ℝ → Prop}
  {N d : ℕ} {f : Fin d → domain}


theorem cut_persistent (b : stop m f N) (h : ℝ) (ℓ : V ℝ) : m.Persists (cut m h ℓ f N) := by
  intro I q w a s t i j v
  have g : chain m f N ≤ Trace.ideal m (q s,w s) :=
    Symmetry.maximal m.law (passed.mp v.2) (closes b)
  have k := Trace.contains_arc a i (Trace.holds (p:=q) (v:=w) j)
  exact ⟨Trace.level v.1 k,passed.mpr (g.trans k.2)⟩

theorem cut_closed (m : Data) (f : Fin d → domain) (N : ℕ) (h : ℝ) (ℓ : V ℝ) :
    m.algebraicOnEnergy h (cut m h ℓ f N) := by
  have s : cut m h ℓ f N ⊆ m.shell h ℓ := fun _ v => v.1
  have e : Family.locus m (cut m h ℓ f N)=cut m h ℓ f N := by
    refine Set.Subset.antisymm (fun r i => ⟨Family.level s i,passed.mpr ?_⟩) (Family.sub s)
    apply le_trans _ i.2
    rintro g j _ ⟨x,a,rfl⟩
    exact (passed.mp a.2) j
  exact e ▸ Family.closed s

theorem cut_largest (s : C ⊆ m.shell h ℓ) (u : m.Invariant (equationsOf C)) :
    C⊆cut m h ℓ f N ↔ ∀ r∈C, ∀ i, pick r.1.pair (f i)=0 := by
  constructor
  · intro a r j i
    rw [←forget r]
    exact (a j).2 i 0 (Nat.zero_le _)
  intro a r j
  refine ⟨s j,fun i k hk => ?_⟩
  clear hk
  have y : row m f i k∈equationsOf C := by
    induction k with
    | zero =>
      rintro _ ⟨x,l,rfl⟩
      change observe (relative x) (baseMap (f i))=0
      rw [forget]
      exact a x l i
    | succ k ih =>
      rw [row,Function.iterate_succ_apply']
      exact u _ ih
  exact y _ (Set.mem_image_of_mem relative j)

end
end Three.Reach
