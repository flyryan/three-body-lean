import IsoConicCover

/-! The two cover parameters vary independently under time and dilation. -/
namespace Three.IsoConic
noncomputable section
open ZPlane LogPole LinePole IsoRatio
variable {E : Type*} [Field E] [CharZero E] {I k j x y u v R d T z α e : E}


variable {K : Type*} [Field K] {i : K →+* E} {F W : E → E}

omit [CharZero E] in
lemma fixed_A (l : Law W) (a : W k=0) (b : W j=0) (v : T≠0) (t : W T=0)
    (r : j≠0) : W (A k j T)=0 := by
  simp only [A,IsoCover.read,IsoParameters.shift,IsoParameters.scale,l.add,quotient l
    (pow_ne_zero 2 r),powerD l,prodD l,l.one,a,b,LineResidue.inv l v,t]
  ring

theorem free (b : Cover I k j x y d T) (l : Law F) (r : Law W)
    (t : ∀ c, F (i c)=0) (s : ∀ z, F z=0 → W z=0)
    (m : F k=0) (a : F j=0) (h : F I=0)
    (u₁ : F x=u) (v₁ : F y=v) (p : W x=x) (q : W y=y)
    (w : area x y u v≠0) :
    LineChart.Free i T (down I x y) := by
  let z := down I x y
  let X := up I x y
  have ux : W X = X := by
    rw [show X=up I x y from rfl,up,r.add,prodD r,s _ h,p,q,zero_mul,zero_add]
  have uz : W z = z := by
    rw [show z=down I x y from rfl,down,r.sub,prodD r,s _ h,p,q,zero_mul,zero_add]
  have vx : F X = up I u v := by
    unfold X up
    rw [l.add,prodD l,h,u₁,v₁,zero_mul,zero_add]
  have vz : F z = down I u v := by
    unfold z down
    rw [l.sub,prodD l,h,u₁,v₁,zero_mul,zero_add]
  let S := fun x => z*F x - F z*W x
  have g : Law S := (l.scale z).minus (r.scale (F z))
  have fixed (x) (p : F x=0) : S x=0 := by unfold S;rw [s _ p,p,mul_zero,mul_zero,sub_zero]
  have y₀ : S z=0 := by unfold S;rw [uz,mul_comm,sub_self]
  refine ⟨S,W,g,r,fun c => fixed _ (t c),fun c => s _ (t c),?_,y₀,uz.trans_ne b.nz⟩
  intro n
  have k₀ := fixed_A g (fixed _ m) (fixed _ a) b.nt n b.nj
  have x₀ : S X=0 := by
    change S (up I x y)=0
    rw [b.upper,prodD g,y₀,k₀,mul_zero,zero_mul,zero_add]
  unfold S at x₀
  rw [ux,vx,vz,mul_comm z,mul_comm (down I u v)] at x₀
  exact mul_ne_zero (mul_ne_zero (by norm_num : (2:E)≠0) b.ne) w
    ((crossed I x y u v).symm.trans x₀)

end
end Three.IsoConic
