import ConePieces

/-! Two leading equations. No assumption that the lift is homogeneous
or that its highest part survives on the cone. -/
namespace Three.System
noncomputable section
open MvPolynomial
variable {R K : Type} [Field R] [Field K] [CharZero K] (M : System R K)

structure PairLaws (G b k : Poly K) : Prop where
  lead : M.D G=M.kin*b
  lower : cut M.kin (M.D k+force M.acceleration G+C M.potential*b)=0

lemma hc_stream (p : Poly K) (n : ℕ) : ∃ k, HC n (M.D p)=M.D k := by
  cases n with
  | zero => exact ⟨0,by rw [M.degree_zero,M.law.zero]⟩
  | succ i => exact ⟨_,free_hc M.law M.dX (free_coeff M.free M.dc) p i⟩

lemma remainder_terms {p b w : Poly K} {k : ℕ}
    (le : p.totalDegree≤k+1)
    (v : M.flow p=M.kin*b-C M.potential*b-w)
    (u : b.totalDegree<k+1) (h : w=0 ∨ w.totalDegree+1<k+1) :
    ∃ f, M.PairLaws (HC (k+1) p) (HC k b) f := by
  have hw {n} (hn : k≤n) : HC n w=0 := by
    rcases h with e|e
    · rw [e,HC,map_zero]
    exact hc_zero w (by omega)
  obtain ⟨q,eq⟩ := M.hc_stream p k
  refine ⟨q,?_,?_⟩
  · rw [←M.flow_top _ _ le,v]
    have a : k+1+1=2+k := by omega
    rw [a,HC,map_sub,map_sub]
    change HC (2+k) (M.kin*b)-HC (2+k) (C M.potential*b)-HC (2+k) w=_
    rw [piece_mul M.weight_kin,piece_const,hc_zero (n:=2+k) b (by omega),hw (by omega),
      mul_zero,sub_zero,sub_zero]
  · have e := congrArg (HC k) v
    simp only [flow,motion,HC,map_add,map_sub] at e
    change HC k (M.D p)+HC k (force M.acceleration p)=
      HC k (M.kin*b)-HC k (C M.potential*b)-HC k w at e
    rw [eq,force_hc,piece_const,hw le_rfl,sub_zero] at e
    rw [e,sub_add_cancel]
    exact cut_zero.mpr (piece_dvd M.weight_kin (dvd_mul_right _ _) _)

lemma surface_terms {p S : Poly K} {c : K} (s : RegularPair M.kin S)
    (h : surface M.kin S M.potential c∣M.flow p) {n : ℕ} (d : p.totalDegree≤n) :
    ∃ b k, M.PairLaws (HC n p) b k := by
  by_cases z : M.flow p=0
  · rcases d.eq_or_lt with e|v
    · obtain ⟨t,u⟩ := M.equation z
      exact ⟨0,t,by rw [←e];exact ⟨by rw [M.free_top z,mul_zero],
        by rw [u,mul_zero,add_zero,map_zero]⟩⟩
    · exact ⟨0,0,by rw [hc_zero _ v];exact ⟨by rw [M.law.zero,mul_zero],
        by rw [M.law.zero,(force_law _).zero,mul_zero,add_zero,add_zero,map_zero]⟩⟩
  obtain ⟨r,e⟩ := h
  have u := (M.flow_deg p).trans (Nat.succ_le_succ d)
  rw [e] at u z
  obtain ⟨pos,b,w,g,l,t⟩ := s.flow_remainder z u
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  exact ⟨_,M.remainder_terms d (e.trans g) l t⟩

#print axioms surface_terms
end
end Three.System
