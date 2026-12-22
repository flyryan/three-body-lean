import FreedomRows

/-! Four strict inclusions inside a real evaluation prime when the
projected position ideal admits arbitrary column changes. -/
namespace Three.RealPhase.Data.Freedom
noncomputable section
open MvPolynomial Restriction Symmetry
variable {J P : Ideal R} {n m : V ℝ}

lemma off_diagonal (u : All J) (p : P.IsPrime) (t : P.height≤4) (k : J≤P)
    (a : row n Xd∉P) (b : row n Yd∈P) (c : row m Xd∈P) (g : row m Yd∉P) :
    J.height≤2 := by
  obtain ⟨D,d,h,_,i,j⟩ := rows u.xy
  simp only [map_zero,map_one,zero_mul,one_mul,add_zero,zero_add] at i j
  obtain ⟨q,v,e⟩ := cut d p (n:=3) (by norm_num;exact t) k h c (by rw [i];exact g)
  have B := core_fixed d (j n) b
  obtain ⟨E,f,w,_,_,l⟩ := rows u.yx
  simp only [map_zero,map_one,zero_mul,one_mul,add_zero] at l
  obtain ⟨_,r,s⟩ := cut f q (n:=2) (by norm_num;exact v) e w B
    (by rw [l];exact fun z => a (core_le _ _ z))
  exact (Ideal.height_mono s).trans r

lemma four (u : All J) {x y : V ℝ} (z : x ×₃ y≠0)
    (k : J≤RingHom.ker (eval (pack x y))) : J.height≤2 := by
  obtain ⟨n,m,r,s,i,w⟩ := duals z
  let P := RingHom.ker (eval (pack x y))
  have p : P.IsPrime := RingHom.ker_isPrime _
  have t := position_bound p
  have a : row n Xd∉P := fun h => r ((pair_rows _ _ _).1.symm.trans h)
  have b : row n Yd∈P := (pair_rows _ _ _).2.trans s
  have c : row m Xd∈P := (pair_rows _ _ _).1.trans i
  have g : row m Yd∉P := fun h => w ((pair_rows _ _ _).2.symm.trans h)
  have e : row n Xd-C (n ⋆₃ x)∈P := by
    rw [RingHom.mem_ker,map_sub,eval_C,(pair_rows _ _ _).1,sub_self]
  have e' : row m Yd-C (m ⋆₃ y)∈P := by
    rw [RingHom.mem_ker,map_sub,eval_C,(pair_rows _ _ _).2,sub_self]
  obtain ⟨D,d,h,l,j,f⟩ := rows u.xx
  simp only [map_zero,map_one,zero_mul,one_mul,add_zero] at j f
  obtain ⟨q,v,o⟩ := cut d p (n:=5) (by norm_num;exact t) k h e
    (by rw [d.sub,j,l,sub_zero];exact a)
  have B := core_fixed d (f n) b
  have G := core_fixed d (by rw [d.sub,f,l,sub_zero]) e'
  have C' := eigen d (j m) c
  obtain ⟨E,F,H,L,U,V⟩ := rows u.yy
  simp only [map_zero,map_one,zero_mul,one_mul,add_zero,zero_add] at U V
  obtain ⟨q',v',o'⟩ := cut F q (n:=4) (by norm_num;exact v) o H G
    (by rw [F.sub,V,L,sub_zero];exact fun z => g (core_le _ _ z))
  have k' := (core_le F _).trans (core_le d P)
  exact off_diagonal u q' v' o' (fun z => a (k' z)) (eigen F (V n) B)
    (core_fixed F (U m) C') (fun z => g (k' z))

end
end Three.RealPhase.Data.Freedom
