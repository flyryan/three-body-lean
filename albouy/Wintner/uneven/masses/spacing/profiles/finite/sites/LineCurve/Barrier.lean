module

public import LineCurve.Picture

@[expose] public section
namespace LineCurve
noncomputable section
open scoped Matrix Classical
open RealPatch Set Filter MvPolynomial
open Four Tilt Horizon Beam LineGuard ExitTest ExitTest.Name


open Topology

def region (p : Eqn) := {x : Fin 2→ℝ | aeval x p≠0}

/-- All four labels are ordered as 0,1,2,3. The first outside gap
is no larger than the last one. The law is common to all masses. -/
def Barrier (p : Eqn) :=
  ∀ {G : LineChart.Frame} {m : Label→ℝ} {I : Set ℝ} {q v : ℝ → Four.Row Label ℝ}
      {U : Four.Row Label ℝ}, 2≤G.v-G.u →
    Separate m I q v U → InOrder U G.u G.v →
    (∀ᶠ t in atTop,leanOn (q t)) → ¬Plane I q →
    aeval ![G.u,G.v] p=0

theorem barrier : ∃ p : Eqn, Safe p ∧ Barrier p := by
  obtain ⟨c,d⟩:=ExitTest.exists_verified Label
  obtain ⟨p,k,h⟩:=covering (L:=ExitTest.equations c) (d.exact 0)
  refine ⟨p,k,?_⟩
  intro G m I q v U b s o r n
  obtain ⟨B,b₀⟩:=s.constant
  have z:= (d.flat s b₀).mp r
  have w:=mt (rank_iff m U B).mp (mt (ExitTest.fixed_iff 0 s b₀).mpr n)
  have a:= (input_iff (m:=m) (u:=U) (b:=B) (data m U B)).mpr ⟨s.away,rfl⟩
  exact h ⟨G,b,data m U B,a,s.run.mass,o,z,w⟩

lemma continuous (p : Eqn) : Continuous fun x : Fin 2→ℝ => aeval x p := by
  have h:=continuous_eval (MvPolynomial.map (algebraMap ℤ ℝ) p)
  simp only [eval_map] at h
  exact h

lemma Safe.dense {p : Eqn} (s : Safe p) : Dense (region p) := by
  apply (RealPatch.independent (ι:=Fin 2)).mono
  intro x k
  have h:AlgebraicIndependent ℚ x:=k
  have v:AlgebraicIndependent ℤ x:=
    h.restrictScalars (FaithfulSMul.algebraMap_injective ℤ ℚ)
  exact fun g=>s.nonzero (v (g.trans (map_zero _).symm))

theorem outside {p : Eqn} (h : Barrier p)
    {G : LineChart.Frame} {m : Label→ℝ} {I : Set ℝ} {q v : ℝ → Four.Row Label ℝ}
    {U : Four.Row Label ℝ} (d : 2≤G.v-G.u)
    (s : Separate m I q v U) (o : InOrder U G.u G.v)
    (f : ∀ᶠ t in atTop,leanOn (q t)) (k : ![G.u,G.v]∈region p) : Plane I q :=
  Classical.byContradiction fun w=>k (h d s o f w)

theorem open_dense :
    ∃ p : Eqn, p≠0 ∧ IsOpen (region p) ∧ Dense (region p) ∧
      ![(3:ℝ),6]∈region p ∧ (∀ G : LineChart.Frame,
        LineSite.Chart G → LineFold.Chart G → ![G.u,G.v]∈region p) ∧ Barrier p := by
  obtain ⟨p,s,h⟩:=barrier
  exact ⟨p,s.nonzero,isOpen_ne_fun (continuous p) continuous_const,s.dense,s.at36,
    fun _=>s.misses,h⟩

end

end LineCurve
