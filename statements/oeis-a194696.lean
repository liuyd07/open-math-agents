import Mathlib

/-!
# A194696: dyadic stabilization of a D-toothpick wedge

Source: https://oeis.org/A194696
Credit: @liuyd07

The second-kind fork rule is described in A194270. Rotate Omar E. Pol's
A194440 figures so the initial unit edge points along the positive first
coordinate. A candidate may end on the wedge boundary, where a tip is frozen.

For the A194692 corner, use the outward side of the zigzag wall at one tip
of the leading edge. The background wall contributes endpoint incidences
and crossing obstructions. The stage count counts new segments alone.
This interpretation agrees with the published A194441 and A194693
prefixes. The A194696 term is twice the positive-index A194693 term.
Natural-valued convergence is stated as eventual equality.
-/

namespace A194696Model

abbrev Point := Int × Int
abbrev Edge := Point × Point

/-- Canonical representative for an undirected grid segment. -/
def edge (a b : Point) : Edge :=
  if a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2) then (a, b) else (b, a)

/-- The crossing diagonal of the same unit square, when the edge is diagonal. -/
def oppositeDiagonal (e : Edge) : Option Edge :=
  if e.1.1 = e.2.1 ∨ e.1.2 = e.2.2 then none
  else some (edge (e.1.1, e.2.2) (e.2.1, e.1.2))

def directions : List Point :=
  [(1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1)]

def displacement (tip previous : Point) : Point :=
  (tip.1 - previous.1, tip.2 - previous.2)

def translate (p d : Point) : Point := (p.1 + d.1, p.2 + d.2)

/-- The neighboring directions in the cyclic grid-direction order. -/
def turns (d : Point) : List Point :=
  let i := directions.idxOf d
  if i < 8 then
    [directions.getD ((i + 7) % 8) (0, 0), directions.getD ((i + 1) % 8) (0, 0)]
  else []

/-- The two endpoints differ by one of the eight unit directions. -/
def Adjacent (a b : Point) : Prop := displacement b a ∈ directions

/-- Static boundary conditions and optionally an uncounted part of the wall. -/
structure Rules where
  inside : Point → Bool
  exposed : Point → Bool
  blocked : Edge → Bool := fun _ => false
  fixedDegree : Point → ℕ := fun _ => 0

structure State where
  occupied : Finset Edge
  fresh : Finset Edge
  deriving DecidableEq

/-- Count both endpoint occurrences, as in the segment simulation. -/
def degree (rules : Rules) (s : State) (p : Point) : ℕ :=
  rules.fixedDegree p + (s.occupied.filter fun e => e.1 = p).card +
    (s.occupied.filter fun e => e.2 = p).card

def isOccupied (rules : Rules) (s : State) (e : Edge) : Bool :=
  decide (e ∈ s.occupied) || rules.blocked e

def hasOpposite (isBlocked : Edge → Bool) (e : Edge) : Bool :=
  match oppositeDiagonal e with
  | none => false
  | some other => isBlocked other

def tipCandidates (rules : Rules) (s : State) (tip previous : Point) : Finset Edge :=
  if degree rules s tip = 1 ∧ rules.exposed tip = true then
    let ends := ((turns (displacement tip previous)).map (translate tip)).toFinset
    (ends.filter fun p => rules.inside p = true).image (edge tip)
  else ∅

def proposals (rules : Rules) (s : State) : Finset Edge :=
  let candidates := s.fresh.biUnion fun e =>
    tipCandidates rules s e.1 e.2 ∪ tipCandidates rules s e.2 e.1
  candidates.filter fun e =>
    (!isOccupied rules s e && !hasOpposite (isOccupied rules s) e) = true

/-- Reject conflicts with old segments before rejecting simultaneous crossings. -/
def step (rules : Rules) (s : State) : State :=
  let candidates := proposals rules s
  let next := candidates.filter fun e => (!hasOpposite (fun f => decide (f ∈ candidates)) e) = true
  ⟨s.occupied ∪ next, next⟩

def advance (rules : Rules) (initial : State) : ℕ → State
  | 0 => initial
  | n + 1 => step rules (advance rules initial n)

end A194696Model

namespace OMA.S_oeis_a194696

open A194696Model

private def wideRules : Rules where
  inside p := decide (2 * |p.2| ≤ p.1 + 2)
  exposed p := decide (0 < p.1 ∧ 2 * |p.2| < p.1 + 2)

private def wideSeed : Edge := edge (0, 0) (1, 0)

private def wideInitial : State :=
  ⟨{wideSeed}, {wideSeed}⟩

/-- A194441, the number of edges added to the wide wedge at stage `n`. -/
def wideIncrement : ℕ → ℕ
  | 0 => 0
  | n + 1 => (advance wideRules wideInitial n).fresh.card

private def cornerSeed : Edge := edge (-1, -1) (0, 0)

/-- Successive points of the wall are `(0,0),(-1,-1),(0,-2),(-1,-3),…`. -/
private def onWall (e : Edge) : Bool :=
  decide (e.1.1 = -1 ∧ e.2.1 = 0 ∧ e.1.2 < 0 ∧ e.1.2 % 2 = 1 ∧
    (e.2.2 = e.1.2 + 1 ∨ e.2.2 = e.1.2 - 1))

private def backgroundDegree (p : Point) : ℕ :=
  if p = (-1, -1) then 1 else
  if (p.1 = 0 ∧ p.2 < 0 ∧ p.2 % 2 = 0) ∨
      (p.1 = -1 ∧ p.2 < 0 ∧ p.2 % 2 = 1) then 2 else 0

private def cornerRules : Rules where
  inside p := decide (2 * p.2 ≤ p.1 + 2)
  exposed p := decide (2 * p.2 < p.1 + 2)
  blocked e := onWall e && decide (e ≠ cornerSeed)
  fixedDegree := backgroundDegree

private def cornerInitial : State :=
  ⟨{cornerSeed}, {cornerSeed}⟩

/-- A194693, the number of edges added to the corner at stage `n`. -/
def cornerIncrement (n : ℕ) : ℕ :=
  if n = 0 then 0 else (advance cornerRules cornerInitial n).fresh.card

theorem main : ∀ n : ℕ, 1 ≤ n →
    ∀ᶠ k : ℕ in Filter.atTop, wideIncrement (2 ^ k + n) = 2 * cornerIncrement n := by
  sorry

end OMA.S_oeis_a194696
