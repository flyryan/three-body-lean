import JetPhysical

/-! Transfer both comparison tests to one coordinate and its first
seven physical derivatives, with the clock variables included. -/
namespace Three.OneJet
noncomputable section
open RealPhase RealPhase.Data Set MvPolynomial

variable {n : ℕ} {I : Set ℝ} {p w : ℝ → Triple} {s t : ℝ} {r : Fin n → ℝ}
  {l : Level} {b : Fin n → Snapshot}

def sampleAt (p : ℝ → Triple) (s : ℝ) (r : Fin n → ℝ) (t : ℝ) : Fin n → Values :=
  fun i => record p (s + r i * t)

def Fixed (I : Set ℝ) (p : ℝ → Triple) (s : ℝ) (r : Fin n → ℝ) :=
  ∀ P : Test Unit n, (∀ t ∈ Sampled.times I s r,
    eval (mark (fun _ => t) (sampleAt p s r t)) P = 0) → P = 0

def Moving (I : Set ℝ) (p : ℝ → Triple) (r : Fin n → ℝ) :=
  ∀ P : Test Bool n, (∀ s, ∀ t ∈ Sampled.times I s r,
    eval (mark (fun k => if k then t else s) (sampleAt p s r t)) P = 0) → P = 0

private def insert {κ σ : Type} (clock : κ → σ) (incl : Sampled.Var n → σ) :
    Test κ n →+* MvPolynomial σ ℝ :=
  eval₂Hom MvPolynomial.C (Sum.elim (fun i => MvPolynomial.X (clock i))
    (fun i => rename incl (Sampled.lift i.1 (scalar i.2))))

private lemma transfer {κ σ : Type} (clock : κ → σ) (incl : Sampled.Var n → σ)
    (x : σ → ℝ) (h : x ∘ incl = Sampled.mark t b) (a : ∀ i, data.Valid (b i))
    (P : Test κ n) :
    eval x (insert clock incl P) = eval (mark (x ∘ clock) (rows ∘ b)) P := by
  have e : (eval x).comp (insert clock incl) = eval (mark (x ∘ clock) (rows ∘ b)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply,insert,eval₂Hom_C,eval_C,eval_C]
    intro i
    rw [RingHom.comp_apply,insert,eval₂Hom_X',eval_X]
    rcases i with i|⟨i,j⟩
    · exact eval_X _
    rw [Sum.elim_inr,eval_rename,h]
    exact Sampled.read i b (a i) _
  exact DFunLike.congr_fun e P

private lemma on_arc (c : data.CartesianMotion I p w) (j : t ∈ Sampled.times I s r) :
    (∀ i, data.Valid (Sampled.readings p w s r t i)) ∧
    rows ∘ Sampled.readings p w s r t = sampleAt p s r t :=
  ⟨fun i => Trace.valid c _ (Trace.holds (j i)),funext fun i => (reading_on c (j i)).symm⟩

theorem Rich.fixed (h : Rich l) (c : data.CartesianMotion I p w)
    (f : FastGrid.Full (shell l) (Sampled.times I s r) (Sampled.readings p w s r)) :
    Fixed I p s r := by
  intro P zero
  let clock : Unit → Sampled.Var n := fun _ => none
  have read (t : ℝ) (b : Fin n → Snapshot) (a : ∀ i, data.Valid (b i)) :
      Sampled.point t b (insert clock id P) = eval (mark (fun _ => t) (rows ∘ b)) P :=
    transfer clock id (Sampled.mark t b) (t:=t) rfl a P
  apply h.free
  intro u y k
  have law (t : ℝ) (j : t ∈ Sampled.times I s r) :
      Sampled.point t (Sampled.readings p w s r t) (insert clock id P) = 0 := by
    obtain ⟨a,e⟩ := on_arc c j
    rw [read _ _ a,e]; exact zero t j
  have g := f _ law (u ()) y k
  rw [read _ _ (fun i => (k i).1)] at g
  exact g

theorem Rich.moving (h : Rich l) (c : data.CartesianMotion I p w)
    (f : FastOrigin.Windows I p w (shell l) r) : Moving I p r := by
  intro P zero
  let clock : Bool → Option (Sampled.Var n) := fun k => if k then some none else none
  have read (s t : ℝ) (b : Fin n → Snapshot) (a : ∀ i, data.Valid (b i)) :
      FastOrigin.point s t b (insert clock some P) =
        eval (mark (fun k => if k then t else s) (rows ∘ b)) P := by
    let x (i : Option (Sampled.Var n)) := i.elim s (Sampled.mark t b)
    have eq : x ∘ clock = fun k => if k then t else s := by funext k; cases k <;> rfl
    rw [← eq]
    exact transfer clock some x (t:=t) rfl a P
  apply h.free
  intro u y k
  have law (s t : ℝ) (j : t ∈ Sampled.times I s r) :
      FastOrigin.point s t (Sampled.readings p w s r t) (insert clock some P) = 0 := by
    obtain ⟨a,e⟩ := on_arc c j
    rw [read _ _ _ a,e]; exact zero s t j
  have g := (f _).mp law (u false) (u true) y k
  rw [read _ _ _ (fun i => (k i).1),
    show (fun k : Bool => if k then u true else u false) = u by funext k; cases k <;> rfl] at g
  exact g

theorem Rich.windows (h : Rich l) (c : data.CartesianMotion I p w)
    (i : s ∈ I) (k : (p s,w s) ∈ shell l)
    (d : cartEquations (Trace.arc I p w) = cartEquations (shell l))
    {rates : Fin (n+1) → ℝ} (inj : Function.Injective rates) :
    Moving I p rates :=
  h.moving c ((FastOrigin.spatial c i k rates).mpr ⟨inj,d⟩)

theorem Rich.catalogue (h : Rich l) {ι : Type} [Countable ι] {k : ι → ℕ}
    (rates : ∀ i, Fin (k i) → ℝ) (nz : ∀ i j, rates i j ≠ 0)
    (inj : ∀ i, Function.Injective (rates i)) :
    ∃ z ∈ shell l, (∃ I p w, (0:ℝ) ∈ I ∧ (p 0,w 0) = z ∧ data.CartesianMotion I p w) ∧
      ∀ ⦃I p w s⦄, data.CartesianMotion I p w → s ∈ I → (p s,w s) = z →
        ∀ j, Fixed I p s (rates j) := by
  have one : (1 : Phase) ∉ equationsOf (shell l) := by
    obtain ⟨z,a⟩ := (data.shell_real l.1 l.2).1
    intro e
    exact one_ne_zero ((map_one (observe (relative z))).symm.trans
      (e _ (mem_image_of_mem _ a)))
  obtain ⟨_,z,_,⟨a,v,g⟩,_⟩ := LevelChart.outside
    (FastCatalog.catalog data l.1 h.1 rates nz inj) one
  exact ⟨z,a,v,fun _ _ _ _ c i e j => h.fixed c (g j c i e)⟩

end
end Three.OneJet
