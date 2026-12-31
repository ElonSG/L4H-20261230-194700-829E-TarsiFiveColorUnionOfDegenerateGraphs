import Mathlib.Data.List.Basic

/-! This is the original contracted-forest model. Its reduction from a full
graph decomposition had an invalid five-clique assumption. See SixteenVertices.md
for the correction and the independent saturated-core proof. -/

namespace TarsiOreBoundary

/-- Positive sizes of the three groups in Kostochka–Yancey's Construction 58
when it extends their eleven-vertex graph H₆,₂ at u₁v₁. -/
def sizes : List (Nat × Nat × Nat) :=
  [(1, 1, 3), (1, 2, 2), (1, 3, 1), (2, 1, 2), (2, 2, 1), (3, 1, 1)]

/-- Vertices 0–4 are the u-clique, 5–9 are the v-clique, 10–14 are
the new clique, and 15 is the remaining vertex w. -/
def vertices := List.range 16

def block (v : Nat) := v / 5

/-- Outside edges, stored once in either orientation. -/
def outsideEdges (p : Nat × Nat × Nat) : List (Nat × Nat) :=
  [(0, 6), (1, 5), (1, 6)] ++
  [2, 3, 4, 7, 8, 9].map (·, 15) ++
  (List.range 5).map (fun i =>
    (if i < p.1 then 0 else if i < p.1 + p.2.1 then 5 else 15, 10 + i))

def outside (p : Nat × Nat × Nat) (v w : Nat) : Bool :=
  (outsideEdges p).contains (v, w) || (outsideEdges p).contains (w, v)

/-- Preceding vertices are encoded as a bitset. The four entries record
connected components in the forest with each of its three cliques contracted. -/
abbrev State := Nat × Vector Nat 4

def initial : State := (0, #v[0, 1, 2, 3])

def merge (labels : Vector Nat 4) (v w : Nat) : Option (Vector Nat 4) :=
  let a := labels.getD (block v) 0
  let b := labels.getD (block w) 0
  if a == b then none else
    some <| labels.map fun j => if j == a || j == b then min a b else j

def retainForest (v : Nat) (labels : Vector Nat 4) :
    List Nat → Option (Vector Nat 4)
  | [] => some labels
  | w :: ws => (merge labels v w).bind fun next => retainForest v next ws

def sparseChoices (neighbors : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | 1 => neighbors.map fun w => [w]
  | 2 => neighbors.flatMap fun w =>
      (neighbors.filter (w < ·)).map fun z => [w, z]
  | _ => []

def stepAt (p : Nat × Nat × Nat) (s : State) (v : Nat) : List State :=
  let earlier := vertices.filter s.1.testBit
  let inBlock := earlier.filter fun w => block v == block w
  let candidates := earlier.filter (outside p v)
  let required := min 2 earlier.length - min 2 inBlock.length
  (sparseChoices candidates required).filterMap fun chosen =>
    (retainForest v s.2 (candidates.filter fun w => !chosen.contains w)).map
      fun next => (s.1 + 2 ^ v, next)

def step (p : Nat × Nat × Nat) (s : State) : List State :=
  (vertices.filter fun v => !(s.1.testBit v)).flatMap (stepAt p s)

def frontier (p : Nat × Nat × Nat) : Nat → List State
  | 0 => [initial]
  | n + 1 => ((frontier p n).flatMap (step p)).eraseDups

inductive Reach (p : Nat × Nat × Nat) : Nat → State → Prop where
  | zero : Reach p 0 initial
  | next {n s t} : Reach p n s → t ∈ step p s → Reach p (n + 1) t

theorem reach_mem_frontier {p : Nat × Nat × Nat} {n : Nat} {s : State}
    (h : Reach p n s) : s ∈ frontier p n := by
  induction h with
  | zero => simp [frontier]
  | next _ hn ih =>
    simp only [frontier, List.mem_eraseDups, List.mem_flatMap]
    exact ⟨_, ih, hn⟩


end TarsiOreBoundary
