import ImpulseSieveDense

/-! Polynomial exceptions are proper on each of two families of slices. -/
namespace Three.ImpulseSieve
noncomputable section
open RealPhase hiding State
open Filter Topology ImpulseGeometry ImpulseBridge
variable {q v : Point} {e f : Edge} {x y w n : V ℝ} {c : ℝ}
variable {a b : V ℝ}

lemma flip (x y a b n : V ℝ) : contrast (-n) x y a b = contrast n x y a b := by
  have eq : -n = (-1:ℝ) • n := by rw [neg_one_smul]
  simp only [eq,contrast,numer,denom,scaled_cross,mul_dot]
  ring

lemma freely_moving (q : Point) (h : Apart q) : ∀ᶠ v in RealPhase.generic, Pass q v := by
  have hq (e : Edge) : edgeAt q e ≠ 0 := (length_pos_iff _).mp (h e)
  apply combine (CoordinateInput.fixed q) CoordinateInput.vary
  · intro e
    obtain ⟨r,s,d⟩ := some_pole (hq e)
    exact ⟨pack r s,by simpa only [area,id_eq,pole,ImpulseGeometry.left,ImpulseGeometry.right] using d⟩
  · intro e f hef
    obtain ⟨v,i,j⟩ := prescribe hef 0 (unit 0)
    refine ⟨v,?_⟩
    norm_num [speed,norm2,i,j,unit,dot3]
  · intro e f hef
    obtain ⟨y,u,t⟩ := oblique (hq e) (hq f)
    obtain ⟨v,i,j⟩ := prescribe hef (y ×₃ edgeAt q f) y
    refine ⟨v,?_⟩
    change gap q v e f ≠ 0
    rcases pole_pair hef v with r|r
    · rw [gap,r,i,j]; exact orthogonal_pair u t
    · rw [gap,r,flip,i,j]; exact orthogonal_pair u t

lemma freely_placed (v : Point) (h : pole v ≠ 0)
    (d : ∀ e f, e ≠ f → speed v e ≠ speed v f) :
    ∀ᶠ q in RealPhase.generic, Pass q v := by
  apply combine CoordinateInput.vary (CoordinateInput.fixed v)
  · intro e
    have ex : ∃ f : Edge, e ≠ f := by
      cases e
      · exact ⟨.y,by decide⟩
      · exact ⟨.x,by decide⟩
      · exact ⟨.x,by decide⟩
    obtain ⟨f,hef⟩ := ex
    obtain ⟨q,w,_⟩ := prescribe hef (pole v) 0
    exact ⟨q,by rw [area,id_eq,w]; exact self_ne h⟩
  · exact fun e f hef => ⟨0,d e f hef⟩
  · intro e f hef
    have hx := velocity_edges h e
    have hy := velocity_edges h f
    have hn : pole v ×₃ edgeAt v e ≠ 0 := by
      intro i
      have j := cross_sq (pole v) (edgeAt v e)
      rw [i,zero_dot,pole_perp,zero_pow (by decide),sub_zero] at j
      exact mul_ne_zero (self_ne h) (self_ne hx) j.symm
    obtain ⟨q,i,j⟩ := prescribe hef (pole v ×₃ edgeAt v e) (pole v)
    refine ⟨q,?_⟩
    change gap q v e f ≠ 0
    rw [gap,contrast,i,j,numer,numer,cross_dot_l,zero_pow (by decide),zero_mul,sub_zero]
    exact mul_ne_zero (pow_ne_zero _ (self_ne hn)) (positive hy (self_ne h)).ne'

end
end Three.ImpulseSieve
