import IntersectionBounds

/-! Integer and metric parts of the mixed annular constructions. The paper proves
the projection and smoothing results for surface curves. The two diagrams below
use their stated band widths and the shifts in the combined boundary orders. -/
namespace ProgressiveBounds

theorem upper_from_two {P : Type} (s : IntersectionBounds.Data P)
    (x y : P) (n u v cap : Nat) (gap : 2*n ≤ u+v+1)
    (hx : u ≤ s.distance x ∨ n ≤ s.distance x)
    (hy : v ≤ s.distance y ∨ n ≤ s.distance y)
    (ix : s.crossings x ≤ cap) (iy : s.crossings y ≤ cap) : s.minimum n ≤ cap := by
  have far : n ≤ s.distance x ∨ n ≤ s.distance y := by
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> omega
  rcases far with h | h
  · exact Nat.le_trans (s.lower h) ix
  · exact Nat.le_trans (s.lower h) iy

/-- Fold geometry gives d+2 ≤ 2r. The 40-crossing genus-two bound then
forces every twist-power example at distance seven or higher to have 1600 crossings. -/
theorem seven_twist_lower {P : Type} (s : IntersectionBounds.Data P) (p : P)
    {k d : Nat} (hk : 1 ≤ k) (hd : 7 ≤ d) (fold : d+2 ≤ 2*s.distance p)
    (lowerFive : 40 ≤ s.minimum 5) : 1600 ≤ k*(s.crossings p*s.crossings p) := by
  have r : 5 ≤ s.distance p := by omega
  have i := Nat.le_trans lowerFive (s.lower r)
  have square : 1600 ≤ s.crossings p*s.crossings p := Nat.mul_le_mul i i
  simpa using Nat.mul_le_mul hk square

def mate : Array Nat := #[3,4,6,0,1,9,2,10,11,5,7,8]
def edge : Array Nat := #[0,1,2,0,1,3,2,4,5,3,4,5]
def rotate (p : Nat) : Nat := 3*(p/3)+(p+1)%3
def representatives : List Nat := (List.range 12).filter (fun p => p < mate[p]!)

structure Overlay where
  x : Array Nat
  y : Array Nat
  flips : List Nat
  inverse : Array Nat
  xShift : Nat
  yShift : Nat
  k : Int
  otherPower : Int

def Overlay.colors (o : Overlay) (boundary : List Nat) : List Bool := Id.run do
  let selected := representatives.filter (fun p => o.flips.contains edge[p]!)
  let ends := selected ++ selected.map (fun p => mate[p]!)
  let mut row : List Bool := []
  for p in boundary do
    for q in ends do
      if rotate (rotate q) = p then
        row := row ++ List.replicate o.y[edge[o.inverse[q]!]!]! true
    let a := List.replicate o.x[edge[p]!]! false
    let b := if ends.contains p then [] else List.replicate o.y[edge[o.inverse[p]!]!]! true
    row := row ++ (if p < mate[p]! then a ++ b else b ++ a)
  return row

def positions (s : List Bool) (b : Bool) : Array Nat :=
  (s.enum.filterMap (fun (j,t) => if t = b then some j else none)).toArray

def liftEnds (ends : Array Nat) (shift circumference : Nat) : Array Nat :=
  (Array.range ends.size).map (fun j =>
    ends[(j+shift)%ends.size]! + circumference*((j+shift)/ends.size))

def Overlay.counts (o : Overlay) : Nat × Nat := Id.run do
  let top := o.colors [0,4,2,7,11,6]
  let bottom := (o.colors [1,5,10,8,9,3]).reverse
  let p := positions top false
  let q := positions top true
  let n := top.length
  let px := liftEnds (positions bottom false) o.xShift n
  let qy := liftEnds (positions bottom true) o.yShift n
  let exterior := (representatives.filter (fun d => o.flips.contains edge[d]!)).foldl
    (fun total d => total + o.x[edge[d]!]! * o.y[edge[o.inverse[d]!]!]!) 0
  let mut first := exterior
  let mut second := exterior
  for j in [:p.size] do
    for l in [:q.size] do
      let h := ((px[j]!:Int) - qy[l]!)/(n:Int) - ((p[j]!:Int) - q[l]!)/(n:Int)
      first := first + (h-o.k).natAbs
      second := second + (h-o.otherPower).natAbs
  return (first,second)

def nine : Overlay := ⟨#[4,9,7,7,4,9], #[29,30,7,7,30,29], [0],
  #[4,3,2,1,0,5,6,7,8,9,10,11], 22,116,-8,7⟩

def eleven : Overlay := ⟨#[30,30,6,6,30,30], #[101,102,24,24,100,103], [2,3],
  #[11,3,9,8,0,6,5,4,10,2,1,7], 59,407,-10,9⟩

theorem nine_crossings : nine.counts = (39804,39636) := by native_decide
theorem eleven_crossings : eleven.counts = (569630,569578) := by native_decide

/-- Clearing denominators in the three-slope cutoff. The middle alternative
states both inequalities needed to bound the absolute value. -/
theorem one_of_three (k h e : Int) (he : 0 ≤ e) :
    2*(h+e) ≤ k+4*e ∨
    (2*(3*h-2*k+3*e) ≤ k+4*e ∧ 2*(2*k-3*h+3*e) ≤ k+4*e) ∨
    2*(2*(k-h)+2*e) ≤ k+4*e := by omega

theorem lower_recurrence {n t u : Nat} (hd : 2*t ≤ n)
    (slopeBound : 8*u ≤ n + 20*(n-2*t) + 16) : 40*t+8*u ≤ 21*n+16 := by omega

/-- The increasing and decreasing costs cross once on either side of 2k/3.
The two conclusions have different bounds, so their finite recurrence uses min. -/
theorem sharper_slopes (k h e : Int) :
    ((3*h ≤ 2*k) ∧
      (2*(h+e) ≤ k+3*e ∨ 2*(2*k-3*h+3*e) ≤ k+3*e)) ∨
    ((2*k ≤ 3*h) ∧
      (5*(3*h-2*k+3*e) ≤ 2*k+12*e ∨ 5*(2*(k-h)+2*e) ≤ 2*k+12*e)) := by omega

def span (width : Array Int) (circle : List Nat) : Int := Id.run do
  let mut x : Int := 0
  let mut lo : Int := 0
  let mut hi : Int := 0
  for p in circle do
    x := x+width[p]!
    lo := min lo x
    hi := max hi x
  return hi-lo

/-- Coordinate differences are multiplied by four; the sum of the two
prefix spans is eight times the centered per-strand error. -/
def checkPolytope (second : Bool) (u v c4 : Int) (expected : Int) : Bool := Id.run do
  let radius := 2+c4
  let vertices : List (Int × Int) := [(radius,0),(-radius,0),(0,radius),(0,-radius)]
  for (alpha,beta) in vertices do
    let a := 2*u-1+alpha
    let aa := 2*u-1-alpha
    let b := 2*v-1+beta
    let bb := 2*v-1-beta
    let total := if second then
        let w := #[a,aa,c4,c4,b,bb]
        span w [0,1,2,4,5,2] + span w [1,3,4,5,3,0]
      else
        let w := #[a,0,aa,b,0,bb]
        span w [0,3,5,2] + span w [1,3,4,5,1,2,4,0]
    if total != expected then return false
  return true

theorem displacement_vertices :
    checkPolytope true 1 0 0 6 && checkPolytope true 0 1 0 6 &&
    checkPolytope true 0 0 2 10 && checkPolytope false 1 0 0 6 &&
    checkPolytope false 0 1 0 6 = true := by decide

/-- Prefix and width difference on each of the four through bands, in units
of one quarter of the excess. The intervening connectors contribute to prefixes. -/
def throughBlocks (which : Bool) (width : Array Int) (circle : List Nat) :
    Array (Int × Int) := Id.run do
  let mut whereAt : Int := 0
  let mut blocks := #[]
  for edgeId in circle do
    let through := if which then [0,1,4,5].contains edgeId else [0,2,3,5].contains edgeId
    if through then blocks := blocks.push (whereAt, width[edgeId]!)
    whereAt := whereAt + width[edgeId]!
  return blocks

def deviation (row : Array (Int × Int)) (den pos : Nat) : Int :=
  let block := row[(pos/den)%4]!
  block.1*(den:Int) + block.2*((pos%den:Nat):Int)

/-- Check the average centered error on the sheets that close at the required
degree. Positions are in units 1/(2q), so every operation here is integral. -/
def slopeHalf (top bottom : Array (Int × Int)) (p q degree : Nat) : Bool := Id.run do
  let mean8 := fun (row : Array (Int × Int)) =>
    row.foldl (fun s b => s+2*b.1+b.2) 0
  let den := 2*q
  let center := (mean8 bottom - mean8 top) * (den:Int)
  let mut total := 0
  let mut count := 0
  for sheet in [:4] do
    let start := sheet*den+1
    let mut x := start
    let mut error := 0
    for _ in [:q*degree] do
      let y := x+2*p
      error := error + (8*(deviation bottom den y - deviation top den x) - center).natAbs
      x := ((4-(y/den)%4)%4)*den + y%den
    if x == start then
      total := total+error
      count := count+q*degree
  return count > 0 && total ≤ 16*den*count

def midpointVertex (which : Bool) (v w c4 : Int) : Bool := Id.run do
  let radius := 2+c4
  for (alpha,beta) in [(radius,0),(-radius,0),(0,radius),(0,-radius)] do
    let a := 2*v-1+alpha
    let aa := 2*v-1-alpha
    let b := 2*w-1+beta
    let bb := 2*w-1-beta
    let width := if which then #[a,aa,c4,c4,b,bb] else #[a,0,aa,b,0,bb]
    let top := throughBlocks which width
      (if which then [0,1,2,4,5,2] else [0,3,5,2])
    let bottom := throughBlocks which width
      (if which then [0,3,5,4,3,1] else [0,4,2,1,5,4,3,1])
    for (p,q,e) in [(0,1,1),(2,1,1),(1,1,2),(3,1,2),
                     (2,3,1),(4,3,1),(8,3,1),(10,3,1)] do
      if !slopeHalf top bottom p q e then return false
  return true

theorem midpoint_error_vertices :
    midpointVertex true 1 0 0 && midpointVertex true 0 1 0 &&
    midpointVertex true 0 0 2 && midpointVertex false 1 0 0 &&
    midpointVertex false 0 1 0 = true := by native_decide

/-- Clear the denominators after setting k = N/4 and E = (N-2t)/2. -/
theorem averaged_recurrence {n t u : Nat} (hn : 2*t ≤ n)
    (allSlopes : 8*u ≤ n+8*(n-2*t))
    (either : 8*u ≤ n+6*(n-2*t) ∨ 10*u ≤ n+12*(n-2*t)) :
    16*t+8*u ≤ 9*n ∧ (12*t+8*u ≤ 7*n ∨ 24*t+10*u ≤ 13*n) := by omega

/-- The 40-crossing seed bound controls powers of magnitude at least two.
The unit case also uses the marked-seed census through 47. -/
theorem eight_twist_lower {i k : Nat} (positive : 1 ≤ k) (seed : 40 ≤ i)
    (unit : k = 1 → 48 ≤ i) : 2304 ≤ k*(i*i) := by
  by_cases h : k = 1
  · have sq : 48*48 ≤ i*i := Nat.mul_le_mul (unit h) (unit h)
    simpa [h] using sq
  · have hk : 2 ≤ k := by omega
    have sq : 40*40 ≤ i*i := Nat.mul_le_mul seed seed
    exact Nat.le_trans (by decide : 2304 ≤ 2*(40*40)) (Nat.mul_le_mul hk sq)

/-- Parse the public CSVs directly. Every nonempty data row must consist of
natural numbers and satisfy the verifier for its particular crossing count. -/
def checkCsv (csv header : String) (first last : Nat) (ok : Nat → List Nat → Bool) : Bool := Id.run do
  let lines := (csv.trim.splitOn "\n").map String.trim
  let rows := lines.drop 1
  if lines.head? != some header || rows.length != last+1-first then return false
  for (i, row) in rows.enum do
    match (row.splitOn ",").mapM String.toNat? with
    | some data => if !ok (first+i) data then return false
    | none => return false
  return true

def seamAccounting (csv : String) (first last : Nat) : Bool :=
  checkCsv csv "crossings,widths,representatives,one,rays,disconnected,paths,survivors"
    first last fun n row => match row with
    | [size,widths,reps,one,rays,disconnected,paths,survivors] =>
      size == n && reps ≤ widths && reps*n == one+rays+disconnected+paths && survivors == 0
    | _ => false

def olderSeven (csv : String) : Bool :=
  checkCsv csv "distance,crossings,widths,shifts,connected,rejected,survivors,complete"
    264 300 fun n row => match row with
    | [dist,size,widths,shifts,connected,rejected,survivors,doneFlag] =>
      dist == 7 && size == n && shifts == n*widths && connected ≤ shifts &&
      rejected == connected && survivors == 0 && doneFlag == 1
    | _ => false

def oldLedger : String := include_str "../computations/minimum/seven-census.csv"
def sevenLedger : String := include_str "../computations/minimum/seven-seams.csv"
def eightLedger : String := include_str "../computations/minimum/eight-seams.csv"

theorem ledger_accounting :
    olderSeven oldLedger && seamAccounting sevenLedger 301 453 &&
    seamAccounting eightLedger 908 1024 = true := by native_decide

#print axioms upper_from_two
#print axioms seven_twist_lower
#print axioms nine_crossings
#print axioms eleven_crossings
#print axioms one_of_three
#print axioms lower_recurrence
#print axioms sharper_slopes
#print axioms displacement_vertices
#print axioms midpoint_error_vertices
#print axioms averaged_recurrence
#print axioms eight_twist_lower
#print axioms ledger_accounting
end ProgressiveBounds
