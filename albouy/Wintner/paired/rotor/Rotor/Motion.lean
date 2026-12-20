module

public import Rotor.Balance

@[expose] public section
noncomputable section
namespace Rotor
open Set Filter Topology Tilt VelocityTriangle
open scoped Matrix
variable {ι : Type} {e : Fin 4 ≃ ι} {b : Bool} {m M : ι → ℝ}
  {q v : ℝ → Four.Row ι ℝ} {I : Set ℝ} {d f n X Y Z : V ℝ}
  {x y z r : Four.Row ι ℝ} {s t a w c h J : ℝ}

/-- A physical description including the full angular momentum, the
signed angular speed and the limiting height at the first single vertex. -/
structure Motion [Fintype ι] (m : ι → ℝ) (e : Fin 4 ≃ ι) (b : Bool)
    (I : Set ℝ) (q v : ℝ → Four.Row ι ℝ) (r : Four.Row ι ℝ)
    (a w : ℝ) (d f n : V ℝ) (J : ℝ) : Prop extends Frame e b r a w d f n where
  symmetry : Mode m e b I q v
  nonzero : J ≠ 0
  fixed : ∀ t ∈ I, area e d (q t) (v t) = J
  spin : ∀ t ∈ I, angular m (q t) (v t) = (inertia m e b * J) • d
  normal : ∀ t ∈ I, Harbor.perpendicular (pole e d (q t)) (q t)
  length : ∀ t ∈ I, pole e d (q t) ⬝ᵥ pole e d (q t) = 1
  change : ∀ t ∈ I, HasDerivAt (fun s=>pole e d (q s))
    (rate e d (q t) (v t) • (d ⨯₃ pole e d (q t))) t
  direction : Tendsto (fun t=>pole e d (q t)) atTop (𝓝 n)
  first_order : Tendsto (fun t=>t • (pole e d (q t)-n)) atTop (𝓝 ((J/w^2) • f))
  speed_limit : Tendsto (fun t=>t^2 * rate e d (q t) (v t)) atTop (𝓝 (J/w^2))
  offset : Tendsto (fun t=>edge e (q t) ⬝ᵥ n) atTop (𝓝 (-J/w))

variable [Fintype ι]

lemma Frame.track (g : Frame e b r a w d f n) (p : Four.Physical M I q v)
    (late : ∀ᶠ t in atTop,t∈I) (l : Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 r))
    (u : Mode m e b I q v) (hm : ∀ i,0<m i)
    (s : m (e 2)=m (e 3)) (k : ∀ t∈I, area e d (q t) (v t)≠0) :
    ∃ J, Motion m e b I q v r a w d f n J := by
  obtain ⟨t,i⟩:=late.exists
  have z:=g.axis u late l
  have C (y) (h : y∈I):=area_const p (fun t g=>(z t g).1) h i
  have A:=late.mono C
  refine ⟨_,g,u,k _ i,C,?_,?_,?_,?_,pole_limit g l,first_order g l (late.mono p.first) A (k _ i),
    rate_limit g l A,height g l (late.mono p.first) A (k _ i)⟩
  · intro y h
    rw [momentum g.basis.en (z y h).1 (z y h).2 hm s u.matched,C _ h]
  · exact fun y h=>(z y h).1.pole
  · exact fun y h=>unit_one (blade_nonzero (k y h))
  · exact fun y h=>rotating (p.first y h) (k y h)

namespace Motion

variable (u : Motion m e b I q v r a w d f n J)
include u

lemma spin_ne (hm : ∀ i,0<m i) (i : t∈I) : angular m (q t) (v t) ≠ 0 := by
  rw [u.spin t i]
  have h : d≠0 := by intro z;simpa [z] using u.basis.en
  exact smul_ne_zero (mul_ne_zero (inertia_pos e b hm).ne' u.nonzero) h

lemma speed_sign (i : t∈I) : 0 < rate e d (q t) (v t) * J := by
  have h:=blade_nonzero (show area e d (q t) (v t) ≠ 0 by rw [u.fixed t i];exact u.nonzero)
  rw [rate,u.fixed t i,div_mul_eq_mul_div,←sq]
  exact div_pos (sq_pos_of_ne_zero u.nonzero) (dot_pos h)

lemma pole_derivative (i : t∈I) : deriv (fun s=>pole e d (q s)) t ≠ 0 := by
  have h:=blade_nonzero (show area e d (q t) (v t) ≠ 0 by rw [u.fixed t i];exact u.nonzero)
  rw [(u.change t i).deriv]
  refine smul_ne_zero (left_ne_zero_of_mul ((u.speed_sign i).ne')) ?_
  intro z
  simpa [z] using tangent u.basis.en h

end Motion

end Rotor
