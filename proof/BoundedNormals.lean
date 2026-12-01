import FiniteDiagrams

/-! Enumerate normal curves using a separate crossing bound on each edge
    of the fan triangulation. Bounds on a diagonal come from the numbers
    of original sides on either side, as in the square-bound paper. -/
namespace BoundedNormals
open FiniteDiagrams

abbrev Triangle := Nat × Nat × Nat

def fits (widths : Array Nat) (t : Triangle) : Bool := Id.run do
  let x := widths[t.1]!
  let y := widths[t.2.1]!
  let z := widths[t.2.2]!
  return (x+y+z)%2 == 0 && x+y ≥ z && x+z ≥ y && y+z ≥ x

/-- When the last edge of a triangle has been set, its corner counts
    have to be nonnegative integers. Reject a prefix only at this point. -/
def extend (opp edges limits : Array Nat) (checks : Array (Array Triangle)) :
    List Nat → Array Nat → Array Route → Array Route
  | [], widths, accumulated =>
    match normalRoute opp edges widths with
    | some route => accumulated.push route
    | none => accumulated
  | i::rest, widths, accumulated => Id.run do
    let mut out := accumulated
    for x in [:limits[i]!+1] do
      let longer := widths.push x
      if checks[i]!.all (fits longer) then
        out := extend opp edges limits checks rest longer out
    return out

def bounded (opp limits : Array Nat) : Array Route := Id.run do
  let edges := sideEdges opp
  let mut checks : Array (Array Triangle) := Array.mkArray limits.size #[]
  for i in [:opp.size/3] do
    let (x,y,z) := (edges[3*i]!,edges[3*i+1]!,edges[3*i+2]!)
    checks := checks.modify (max x (max y z)) (fun ts => ts.push (x,y,z))
  return extend opp edges limits checks (List.range limits.size) #[] #[]

def fanLimits (faces : Faces) (opp : Array Nat) : Array Nat := Id.run do
  let mut sides := #[]
  for f in faces do
    if f.size ≥ 3 then
      let mut incoming := 1
      for j in [1:f.size-2] do
        let diagonal := min (j+1) (f.size-j-1)
        sides := ((sides.push incoming).push 1).push diagonal
        incoming := diagonal
      sides := ((sides.push incoming).push 1).push 1
  let mut limits := #[]
  for d in [:opp.size] do
    if d < opp[d]! then limits := limits.push sides[d]!
  return limits

def firstMoves (w : Code) (bound : Nat) : Triangulation × Array Route := Id.run do
  let fs := cutFaces w
  let tr := triangulate fs w.size
  return (tr, bounded tr.opp ((fanLimits fs tr.opp).map (bound*·)))

structure Row where
  opp : Array Nat
  limits : Array Nat
  value : Array Route
  correct : value = bounded opp limits

abbrev Cache := Lean.HashMap (List Nat × List Nat) Row

def certifiedRoutes (opp limits : Array Nat) (cache : Cache) :
    {rs : Array Route // rs = bounded opp limits} × Cache := Id.run do
  let key := (opp.toList,limits.toList)
  if let some row := cache.find? key then
    if h : row.opp = opp ∧ row.limits = limits then
      return (⟨row.value, by rw [row.correct,h.1,h.2]⟩,cache)
  let rs := bounded opp limits
  return (⟨rs,rfl⟩,cache.insert key ⟨opp,limits,rs,rfl⟩)

def excludesFour (word : Code) (genus start stop : Nat) : Bool × Nat := Id.run do
  let (root,rows) := firstMoves word 2
  let defect := 2*genus-2
  let mut cache : Cache := {}
  let mut terminals := 0
  for i in [start:min stop rows.size] do
    let child := neighbor root rows[i]!
    let faces := cutFaces child
    if child.isEmpty || faces.size+defect != child.size then return (false,terminals)
    let tr := triangulate faces child.size
    let (routes,more) := certifiedRoutes tr.opp (fanLimits faces tr.opp) cache
    cache := more
    for r in routes.val do
      let leaf := neighbor tr r
      if leaf.isEmpty || (cutFaces leaf).size+defect != leaf.size then
        return (false,terminals)
      terminals := terminals+1
  return (true,terminals)

end BoundedNormals
