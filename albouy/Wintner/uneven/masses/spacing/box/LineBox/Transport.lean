module

public import LineBox.Scale
public import LineBox.Inputs

@[expose] public section
noncomputable section
namespace LineBox
open LineGuard LineSeries LinePath Four Set Filter Topology
open scoped Matrix Classical
variable {μ X : Vec Ball} {m Y : Vec ℝ}
  {a b l r t u z : Ball} {A B L R T U Z : ℝ}

lemma Slim.transport {d : Seed Ball} {e : Seed ℝ} (f : Paired relation d e 8) :
    Paired Slim.link (Slim.launch d) e 8 :=
  ⟨fun i=>Slim.fromBall (f.X i),fun i=>Slim.fromBall (f.U i),fun i=>Slim.fromBall (f.V i),
    fun i=>Slim.fromBall (f.μ i),fun i j=>Slim.fromBall (f.cube i j),
    fun i j ij=>Slim.fromBall (f.sq i j ij),Slim.fromBall f.a,Slim.fromBall f.w,
    fun i v=>Slim.fromBall (f.gain i v),fun i v=>Slim.fromBall (f.drift i v),
    fun i v j w=>Slim.fromBall (f.slope i v j w)⟩

theorem transport (hm : Matches μ m) (hx : Matches X Y) (ho : StrictMono Y)
    (hl : Covers l L) (hb : Covers b B) (ht : Covers t T) (hr : Covers r R) :
    Rows (compact μ X l b t r) (rates (template m Y (baseEdges Y) L B T R)) := by
  intro n k hn hk a u z A U Z ha hu hz
  have f:=Slim.transport (inputs hm hx ho hl hb ht hr ha hu hz)
  exact Covers.div (f.row (n:=n) (by omega)) (power_ok ha hk)

end LineBox
