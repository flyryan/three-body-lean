import RadialNormal

/-! The three squared distances and any chosen half-derivative
are algebraically independent on every full real joint level. -/
namespace Three.RealPhase.Data.Radial
noncomputable section
open Three.Radial Symmetry MvPolynomial

theorem single_clear (m : Data) (h) (ℓ) (e) : Clear (Full m h ℓ) (single e) := by
  intro g y
  obtain ⟨u,v,a,z⟩ := pick m e
  obtain ⟨Q,q,b,t,k,f⟩ := release a z y
  have n : normalXY ⋆₃ normalXY∉Q := fun i => normal_out m h ℓ (b i)
  have d := m.impulse_law 0 normalXY
  have d' := m.impulse_law normalXY 0
  have l := dot_mem_col k normalXY
  obtain ⟨U,p,s,tU,i⟩ := drop_one (n:=2) d q (by norm_num;exact t) (dot_mem_col k Xcol) (by rw [dX];exact n)
  have j := i _ (dot_mem_col k Ycol) (by rw [m.dot_y_imp,cross_zero,zero_dot])
  obtain ⟨W,w,r,tW,i'⟩ := drop_one (n:=1) d' p (by norm_num;exact tU) j (by rw [dY];intro j;exact n (by simpa using s.le (U.neg_mem j)))
  have kn := i' _ (i _ l (dFirst m ℓ)) (dSecond m ℓ)
  have y' := i' _ (i _ f (held m e _ _ (ortho m e ⟨dot_zero _,dot_zero _⟩ perpendicular) g)) (held m e _ _ (ortho m e perpendicular ⟨dot_zero _,dot_zero _⟩) g)
  obtain ⟨V',_,_,b',r'⟩ := drop_one (n:=0) (kick_law m u v Ycol) w (by simpa using tW) kn
    (by rw [dThird];exact w.mul_notMem (scalar_out w a.ne') (fun l=> n (s.le (r.le l))))
  have b₀ := Ideal.height_eq_zero_iff_eq_bot.mp (le_antisymm b' bot_le)
  apply single_free m e g
  rw [←b₀]
  exact r' _ y' (chosen z Ycol g)
end
end Three.RealPhase.Data.Radial
