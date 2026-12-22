import IsoFlexMove

/-! All constant choices are available over a closed field. -/
namespace Three.IsoFlex
noncomputable section
open ZPlane LogPole LinePole IsoRatio IsoConic
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {e : ℝ} {F W : E → E}
  {x y u v R α γ I k j : E}


variable {K : Type*} [Field K] [IsAlgClosed K] {ι : K →+* E}

theorem available (m : Motion c e F x y u v R α γ)
    (lift : ∀ a, F a=0 → ∃ d, ι d=a) :
    ∃ a b d h r s : K, IsoParameters.Shape b d ∧
      IsoConic.Frame (ι a) (ι b) (ι d) ∧ (ι b)^2=γ ∧
      ι h=IsoPositions.energy α (c e) x R u v/2 ∧ ι r=α ∧
      ι s=eta (ι a) (ι b) (ι d) α (c e) ∧ r≠0 ∧ s≠0 := by
  obtain ⟨g,gg⟩:=lift γ m.gm
  have n : g≠0 := by apply (map_ne_zero_iff _ ι.injective).mp;rw [gg];exact m.ng
  have u₀ : g-1≠0 := by
    apply (map_ne_zero_iff _ ι.injective).mp
    rw [map_sub,map_one,gg]
    exact right_ne_zero_of_mul (a:=c e) (by rw [m.units];norm_num)
  obtain ⟨a,b,d,bd,j,t⟩:=choose (ι:=ι) n u₀
  obtain ⟨h,hh⟩:=lift _ (energy_fixed m)
  obtain ⟨r,rr⟩:=lift α m.ax
  obtain ⟨p,pp⟩:=lift (c e) (m.fixed e)
  let s:=eta a b d r p
  have ss : ι s=eta (ι a) (ι b) (ι d) α (c e) := by
    simp only [s,eta,map_div₀,map_mul,map_neg,rr,pp]
  exact ⟨a,b,d,h,r,s,bd,j,t.trans gg,hh,rr,ss,
    (map_ne_zero_iff _ ι.injective).mp (rr.trans_ne m.na),
    (map_ne_zero_iff _ ι.injective).mp (ss.trans_ne (weight_ne m j))⟩

end
end Three.IsoFlex
