module

public import Harbor.Rescale

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
def lineRule (X A B Y C F Z U W : V ℝ) : Prop :=
  let D:=U-fit X Y Z A C
  (X ⨯₃ Y) ⬝ᵥ Z=0 ∧ (X ⨯₃ Y) ⬝ᵥ D=0 ∧
    D ⨯₃ (W - fit X Y Z B F -(3:ℝ) • fit X Y D A C)=0

lemma limit_dot {l : Filter ℝ} (a : Tendsto x l (𝓝 X)) (b : Tendsto y l (𝓝 Y)) :
    Tendsto (fun t=>x t ⬝ᵥ y t) l (𝓝 (X ⬝ᵥ Y)) :=
  tendsto_finsetSum (f:=fun i t=>x t i * y t i) (a:=fun i=>X i*Y i) _
    fun i _=>(tendsto_pi_nhds.mp a i).mul (tendsto_pi_nhds.mp b i)

lemma limit_cross {l : Filter ℝ} (a : Tendsto x l (𝓝 X)) (b : Tendsto y l (𝓝 Y)) :
    Tendsto (fun t=>x t ⨯₃ y t) l (𝓝 (X ⨯₃ Y)) := by
  have e (j k : Idx) := ((tendsto_pi_nhds.mp a j).mul (tendsto_pi_nhds.mp b k)).sub
    ((tendsto_pi_nhds.mp a k).mul (tendsto_pi_nhds.mp b j))
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact e 1 2
  · exact e 2 0
  · exact e 0 1

lemma limit_fit {l : Filter ℝ} (a : Tendsto x l (𝓝 X)) (b : Tendsto y l (𝓝 Y))
    (e : X ⨯₃ Y ≠ 0) (c : Tendsto z l (𝓝 Z))
    (p : Tendsto f l (𝓝 U)) (q : Tendsto g l (𝓝 W)) :
    Tendsto (fun t=>fit (x t) (y t) (z t) (f t) (g t)) l (𝓝 (fit X Y Z U W)) := by
  have n:=limit_cross a b
  have w:=limit_cross n c
  exact ((limit_dot n n).inv₀ (dot_pos e).ne').smul
    (((limit_dot b w).smul p).sub ((limit_dot a w).smul q))

lemma lineRule.limit {l : Filter ℝ} [l.NeBot] {a b c d : ℝ→V ℝ}
    (hx : Tendsto x l (𝓝 X)) (hy : Tendsto y l (𝓝 Y)) (e : X ⨯₃ Y≠0)
    (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) (hc : Tendsto c l (𝓝 C))
    (hd : Tendsto d l (𝓝 F)) (hz : Tendsto z l (𝓝 Z)) (hf : Tendsto f l (𝓝 U))
    (hg : Tendsto g l (𝓝 W))
    (p : ∀ᶠ t in l,lineRule (x t) (a t) (b t) (y t) (c t) (d t) (z t) (f t) (g t)) :
    lineRule X A B Y C F Z U W := by
  have w:=hf.sub (limit_fit hx hy e hz ha hc)
  have k:=(hg.sub (limit_fit hx hy e hz hb hd)).sub
    ((tendsto_const_nhds (x:=(3:ℝ))).smul (limit_fit hx hy e w ha hc))
  exact ⟨tendsto_nhds_unique_of_eventuallyEq (limit_dot (limit_cross hx hy) hz)
    tendsto_const_nhds (p.mono fun _ j=> j.1),
    tendsto_nhds_unique_of_eventuallyEq (limit_dot (limit_cross hx hy) w)
      tendsto_const_nhds (p.mono fun _ j=> j.2.1),
    tendsto_nhds_unique_of_eventuallyEq (limit_cross w k)
      tendsto_const_nhds (p.mono fun _ j=> j.2.2)⟩

end Harbor
