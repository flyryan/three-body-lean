/-!
## Amplifying an ambiguity

Let V and W have the same radial products and squared speeds on all
three edges, but different alternating products. Move the two velocities
out from their midpoint by the same factor. Each squared speed acquires
the same increment on the two sides of the comparison. The increment
is s(1+s) times the squared difference of the original edge velocities.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Sides.Scatter
open Turn (rates Rates)

variable {P V W R : Triple3} {d : ℝ}

lemma sub_edges (V W : Triple3) :
    a (V-W) = a V - a W ∧ b (V-W) = b V - b W ∧ c (V-W) = c V - c W := by
  simp only [a,b,c,Prod.fst_sub,Prod.snd_sub]
  exact ⟨by module,by module,by module⟩

lemma zero_rates (h : rows P V = rows P W) : rates P (V-W) = 0 := by
  obtain ⟨x,y,z⟩ := sub_edges V W
  simp only [rows,data,Prod.mk.injEq] at h
  rw [rates,x,y,z,inner_sub_right,inner_sub_right,inner_sub_right,
    h.1.2.1,h.2.1.2.1,h.2.2.2.1,sub_self,sub_self,sub_self]
  rfl

lemma distinct (hz : rates P R = 0) (hj : skew P R ≠ 0) : Sundman.ordinary R := by
  simp only [rates,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero] at hz
  obtain ⟨x,y,z⟩ := hz
  rw [Congruence.last P,Congruence.last R,inner_neg_left,inner_neg_right,
    neg_neg,inner_add_left,inner_add_right,inner_add_right,x,y] at z
  rw [skew,real_inner_comm (b P) (a R)] at hj
  rw [ordinary_edges]
  change a R ≠ 0 ∧ b R ≠ 0 ∧ c R ≠ 0
  refine ⟨fun he => hj ?_,fun he => hj ?_,fun he => hj ?_⟩
  · rw [he,inner_zero_right] at z ⊢
    linarith
  · rw [he,inner_zero_right] at z ⊢
    linarith
  · rw [Congruence.last,neg_eq_zero] at he
    have e := congrArg (fun u => ⟪a P,u⟫) he
    simp only [inner_add_right,inner_zero_right,x] at e
    linarith

lemma skew_sub (P V W : Triple3) : skew P (V-W) = skew P V-skew P W := by
  simp only [skew,(sub_edges V W).1,(sub_edges V W).2.1,inner_sub_left,inner_sub_right]
  ring

lemma skew_add (P V R : Triple3) (s : ℝ) :
    skew P (V+s • R) = skew P V+s*skew P R := by
  simp only [skew,(edges V R s).1,(edges V R s).2.1,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right]
  ring

def mark (s : ℝ) (R : E) (x : ℝ × ℝ × ℝ) :=
  (x.1,x.2.1,x.2.2+s*(1+s)*⟪R,R⟫)

lemma update {X V W : E} (h : data X V = data X W) (s : ℝ) :
    data X (V+s • (V-W)) = mark s (V-W) (data X V) := by
  simp only [data,Prod.mk.injEq] at h
  simp only [data,mark,inner_add_right,inner_add_left,real_inner_smul_left,real_inner_smul_right,
    inner_sub_left,inner_sub_right,real_inner_comm W V,h.2.1,h.2.2,Prod.mk.injEq]
  exact ⟨trivial,by ring,by ring⟩

lemma marked (h : rows P V = rows P W) (s : ℝ) :
    rows P (V+s • (V-W)) =
      (mark s (a V-a W) (rows P V).1,mark s (b V-b W) (rows P V).2.1,
       mark s (c V-c W) (rows P V).2.2) := by
  obtain ⟨x,y,z⟩ := sub_edges V W
  obtain ⟨i,j,k⟩ := edges V (V-W) s
  simp only [rows,Prod.mk.injEq] at h
  simp only [rows,i,j,k,x,y,z,update h.1,update h.2.1,update h.2.2]

lemma both (h : rows P V = rows P W) (s : ℝ) :
    rows P (V+s • (V-W)) = rows P (W+s • (W-V)) := by
  rw [marked h,marked h.symm,h,← neg_sub (a V) (a W),← neg_sub (b V) (b W),
    ← neg_sub (c V) (c W)]
  simp only [mark,inner_neg_left,inner_neg_right,neg_neg]

lemma recover {x y : ℝ × ℝ × ℝ} {U Z : E} {s : ℝ} (hs : 0 ≤ s)
    (u : mark s U x = mark s Z y) (v : mark (s+1) U x = mark (s+1) Z y) : x = y := by
  simp only [mark,Prod.mk.injEq] at u v
  refine Prod.ext u.1 (Prod.ext u.2.1 (sub_eq_zero.mp ?_))
  apply (mul_eq_zero.mp (show (2*s+2)*(x.2.2-y.2.2) = 0 from ?_)).resolve_left (by linarith)
  linear_combination (s+1)*(s+2)*u.2.2 - s*(s+1)*v.2.2

lemma two_times (h : rows P V = rows P W) {s : ℝ} (hs : 0 ≤ s)
    (u : Uniform P (V+s • (V-W))) (v : Uniform P (V+(s+1) • (V-W))) : Uniform P V := by
  rw [Uniform,marked h] at u v
  exact ⟨recover hs u.1 v.1,recover hs u.2 v.2⟩

theorem triangular (M : Masses) (hd : 0 < d) (hp : 2*d < gap P) (hn : ¬Collinear P)
    (r : Rates) :
    ∃ V W, Swift M d P V ∧ Swift M d P W ∧ rates P V = r ∧ rates P W = r ∧
      rows P V = rows P W ∧ skew P V ≠ skew P W ∧ ¬Uniform P V := by
  have ho := (positive P).mp (by linarith only [hd,hp])
  obtain ⟨V,W,hv,hw,eq,j,u⟩ := Turn.alternatives ho hn r
  have forward := growing M V hd hp
    (distinct (zero_rates eq) (by rw [skew_sub];exact sub_ne_zero.mpr j)) (zero_rates eq)
  have reverse := growing M W hd hp
    (distinct (zero_rates eq.symm) (by rw [skew_sub];exact sub_ne_zero.mpr j.symm)) (zero_rates eq.symm)
  obtain ⟨B,hB⟩ := eventually_atTop.mp ((forward.and reverse).and (eventually_ge_atTop 0))
  have pick : ∃ s : ℝ, B ≤ s ∧ ¬Uniform P (V+s • (V-W)) := by
    by_contra! all
    exact u (two_times eq (hB B le_rfl).2 (all B le_rfl) (all (B+1) (by linarith)))
  obtain ⟨s,hs,hs'⟩ := pick
  obtain ⟨⟨hu,hv'⟩,hnn⟩ := hB s hs
  refine ⟨_,_,hu,hv',(same_rates V (zero_rates eq) s).trans hv,
    (same_rates W (zero_rates eq.symm) s).trans hw,both eq s,?_,hs'⟩
  rw [skew_add,skew_add,skew_sub,skew_sub]
  intro e
  have : (1+2*s)*(skew P V-skew P W) = 0 := by linear_combination e
  exact (mul_ne_zero (by linarith only [hnn]) (sub_ne_zero.mpr j)) this

end ThreeBody.Space.Sides.Scatter
end
end
