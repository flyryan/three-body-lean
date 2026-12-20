import UmbilicOrigin

/-! Three distinct unit points in the horizontal plane cannot lie
on a line. We also identify the bisecting plane of a pair. -/
namespace Three.Umbilic
noncomputable section
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {x y z a t : V E} {b : E}

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma vertical (p : x 0=0) (q : x 1=0) (r : y 2=0) : y ⋆₃ x=0 := by
  rw [dot_comm,axis _ _ p q,r,mul_zero]

lemma bisector (fx : x 2=0) (fy : y 2=0) (k : (x ×₃ y) 2≠0)
    (i : x ⋆₃ x=1) (j : y ⋆₃ y=1) (h : a 2=0) (u : a ⋆₃ x≠0)
    (s : a ⋆₃ (x+y)=0) (b : a ⋆₃ t=0) : x ⋆₃ t=y ⋆₃ t := by
  have l := (strict i j k).2
  let d := (a ⋆₃ x)/(1-x ⋆₃ y)
  have n := (sub_pos.mpr l).ne'
  have b' : d*(1-x ⋆₃ y)=a ⋆₃ x := div_mul_cancel₀ _ n
  have w : d≠0 := left_ne_zero_of_mul (b'.trans_ne u)
  rw [dot_add] at s
  have e : a-d • (x-y)=0 := by
    obtain ⟨r,q⟩ := first_pair (u:=a-d • (x-y)) fx fy k
      (by rw [dot_sub,dot_comm x a,dot_mul,dot_sub,i,b',sub_self])
      (by rw [dot_sub,dot_comm y a,dot_mul,dot_sub,j,dot_comm y];linear_combination s+b')
    exact components r q (by rw [Pi.sub_apply,Pi.smul_apply,Pi.sub_apply,fx,fy,h,sub_zero,smul_zero,sub_zero])
  rw [sub_eq_zero.mp e,mul_dot,sub_dot] at b
  exact sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_left w)

lemma on_line (fx : x 2=0) (fy : y 2=0) (fz : z 2=0) (k : (x ×₃ y) 2≠0)
    (i : x ⋆₃ x=1) (j : y ⋆₃ y=1) (u : x ⋆₃ a=b) (v : y ⋆₃ a=b) (w : z ⋆₃ a=b)
    (n : b≠0) : z ⋆₃ (x+y)=1+x ⋆₃ y := by
  obtain ⟨r,s,_⟩ := meet i j k
  obtain ⟨p,q⟩ := first_pair (u:=a-b • outer x y) fx fy k
    (by rw [dot_sub,dot_mul,r,u,mul_one,sub_self])
    (by rw [dot_sub,dot_mul,s,v,mul_one,sub_self])
  have t := vertical p q fz
  rw [dot_sub,w,dot_mul,sub_eq_zero] at t
  have e := mul_left_cancel₀ n ((mul_one b).trans t)
  rw [outer,dot_mul] at e
  have h := (strict i j k).1
  have r' : 1+x ⋆₃ y≠0 := by linarith
  have b' := congrArg ((1+x ⋆₃ y)*·) e.symm
  rwa [mul_inv_cancel_left₀ r',mul_one] at b'

lemma not_line (fx : x 2=0) (fy : y 2=0) (fz : z 2=0) (k : (x ×₃ y) 2≠0)
    (l : (x ×₃ z) 2≠0) (r' : (y ×₃ z) 2≠0) (i : x ⋆₃ x=1) (j : y ⋆₃ y=1) (p : z ⋆₃ z=1)
    (u : x ⋆₃ a=b) (v : y ⋆₃ a=b) (w : z ⋆₃ a=b) : b=0 := by
  by_contra n
  have t := on_line fx fy fz k i j u v w n
  have r := on_line fx fz fy l i p u w v n
  rw [dot_add,dot_comm z x,dot_comm z y] at t
  rw [dot_add,dot_comm y x] at r
  have e : y ⋆₃ z=1 := by linear_combination (t+r)/2
  exact (strict j p r').2.ne e
end
end Three.Umbilic
