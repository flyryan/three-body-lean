module

public import ThreeBody.FlyMirror
public import ThreeBody.EscapeSphere
public import ThreeBody.EscapeHeight

/-! # A neighborhood of a finite reference flight can be controlled all at once -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

def near (d : ℝ) (p : Phase) := CloseToCircle d (base p) (outer p)
def height (p : Phase) := (outer p).im
def drift (p : Phase) := (speed p).im
def outside (R : ℝ) (p : Phase) := R < height p ∧ 1/4 < drift p ∧ length p < 50

lemma near_open (d : ℝ) {p : Phase} (hp : near d p) : ∀ᶠ q in 𝓝 p, near d q := by
  have hx : Continuous base := by unfold base root; fun_prop
  have hy : Continuous outer := by unfold outer; fun_prop
  have h₁ := (hx.inner (𝕜 := ℝ) hy).abs.const_mul (4*√3)
  have h₂ := (((hx.norm.pow 2).const_mul 3).add ((hy.norm.pow 2).const_mul 4)).const_mul d
  exact (isOpen_lt h₁ h₂).mem_nhds hp

lemma outside_open (R : ℝ) {p : Phase} (hp : outside R p) :
    ∀ᶠ q in 𝓝 p, outside R q := by
  have h₁ : Continuous height := Complex.imCLM.continuous.comp
    (show Continuous outer by unfold outer; fun_prop)
  have h₂ : Continuous drift := Complex.imCLM.continuous.comp
    (show Continuous speed by unfold speed; fun_prop)
  have h₃ : Continuous length := by unfold length root; fun_prop
  exact (h₁.continuousAt.eventually (lt_mem_nhds hp.1)).and
    ((h₂.continuousAt.eventually (lt_mem_nhds hp.2.1)).and
      (h₃.continuousAt.eventually (gt_mem_nhds hp.2.2)))

def crosses (d R : ℝ) (p : Phase) := ∃ T > 0, ∃ z, z 0 = p ∧ Run z T ∧
  (∀ t ∈ Icc 0 T, near d (z t)) ∧ outside R (z T)

lemma follow {z : ℝ → Phase} {R : ℝ} (H : Run z T) (ht : 0 < T)
    (hn : ∀ t ∈ Icc 0 T, near d (z t)) (ho : outside R (z T)) :
    ∀ᶠ p in 𝓝 (z 0), crosses d R p := by
  let P (p : Phase) := p ∈ domain ∧ near d p
  have hP (p : Phase) (hp : P p) : ∀ᶠ q in 𝓝 p, P q :=
    (eventually_mem_set.mpr (domain_open.mem_nhds hp.1)).and (near_open d hp.2)
  have G : FlowPiece field P T z := fun t h => ⟨⟨H.valid h,hn t h⟩,H.deriv h⟩
  filter_upwards [G.tracked ht.le (fun p hp => field_regular p hp.1) hP
    (outside R) (outside_open R ho)] with p hp
  obtain ⟨w,h₀,hw,hh⟩ := hp
  exact ⟨T,ht,w,h₀,fun t h => ⟨(hw t h).1.1,(hw t h).2⟩,fun t h => (hw t h).1.2,hh⟩

end ThreeBody.Release.Escape.Lift
