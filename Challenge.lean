/-
  Challenge.lean — Track W23A (`w23a_formal_query_lifting_and_williams_acc0`)
  Palomar v0.4 Choice-Free Pure-`Init` Lean v4.36.0 Specification (15 Theorems):
    1. Pillar A (`GadgetLifting`): Constructive Boolean decision trees (`DTree`),
       block sensitivity vs. decision-tree depth (`bs_le_depth`), constructive
       monochromatic rectangle rank (`rectRank`), protocol rank bound
       (`protocol_rank_bound`), fooling-set lower bound (`fooling_set_le_rectRank`),
       `SimulationCert`-backed deterministic query-to-communication gadget lifting
       (`gadget_lift`), concrete all-`n` 2-bit `NEQ_2` lift over `OR_n`
       (`neq2_or_concrete_gadget_lift`), and `#n31` / `K31` rejection of degenerate
       constant `0`-bit gadget lifting (`k31_constant_zero_bit_gadget_lift_rejected`).
    2. Pillar B (`WilliamsCompiler` + Honest Barrier Separator): Constructive `ACC⁰ → SYM⁺`
       (`SymPlus n`) to multilinear integer polynomial compiler (`sym_eval_poly_int_exact`,
       `sym_eval_correct`), quantitative resource-savings `FastSATCompiler → CAPPWitness`
       (`compile_capp`), inhabited `Nonempty CertifiedWilliamsFrame` (`compiler_nonvacuous`),
       `#n32` / `K32` rejection of exponential-blowup compilation
       (`k32_exponential_blowup_compiler_rejected`), and Puzzle Piece #5 constructive
       meta-complexity barrier separator (`fast_sat_compiler_does_not_force_largeness`).
    3. Pillar C (`SoSPseudoExpectation` — Proof-Complexity Pillar 4): Denominator-cleared
       integer `LDL^T` moment-matrix square nonnegativity (`gram_ldlt_certifies_sos_square_nonneg`),
       degree-indexed Sum-of-Squares / Positivstellensatz pseudo-expectation soundness
       (`pseudoExpect_sos_refutation_impossible`), and concrete unsatisfiable 3-spin XOR-2 /
       Parity-Cut degree-2 SoS lower bound paired with negative-pivot mutation rejection
       (`parity_xor2_degree2_sos_and_negative_pivot_witness`).
-/
module

prelude
public import Init.Data.Fin.Basic
public import Init.Data.List.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Int.Pow

@[expose] public section

namespace QueryLiftingWilliamsAndSoS

-- ============================================================================
-- PART 0: Total Choice-Free Structural List Combinators (`0 Nat.sub`)
-- ============================================================================

def InList {α : Type} (x : α) : List α → Prop
  | [] => False
  | y :: ys => x = y ∨ InList x ys

def listMap {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: listMap f xs

def listFlatMap {α β : Type} (f : α → List β) : List α → List β
  | [] => []
  | x :: xs => f x ++ listFlatMap f xs

def listFilter {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs =>
    match p x with
    | true => x :: listFilter p xs
    | false => listFilter p xs

def listAll {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && listAll p xs

def listAny {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => p x || listAny p xs

-- ============================================================================
-- PART I: Pillar A — Decision Trees, Block Sensitivity, Rectangle Rank & Lifting
-- ============================================================================

abbrev Bits (n : Nat) := Fin n → Bool
abbrev BoolFn (n : Nat) := Bits n → Bool

def boolToNat : Bool → Nat
  | false => 0
  | true => 1

def boolToInt : Bool → Int
  | false => 0
  | true => 1

def isIntOne : Int → Bool
  | .ofNat 1 => true
  | _ => false

def isPosInt : Int → Bool
  | .ofNat (_ + 1) => true
  | _ => false

def intLtBool (a b : Int) : Bool :=
  isPosInt (b - a)

def natMax (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => b
  | false => a

def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => natMax x (listMax xs)

def allFin : (N : Nat) → List (Fin N)
  | 0 => []
  | N + 1 =>
    ⟨0, Nat.zero_lt_succ N⟩ ::
      listMap (fun i : Fin N => ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (allFin N)

def extendBit {n : Nat} (b : Bool) (p : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun i =>
    match i with
    | ⟨0, _⟩ => b
    | ⟨k + 1, hk⟩ => p ⟨k, Nat.lt_of_succ_lt_succ hk⟩

def allBits : (n : Nat) → List (Bits n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => listMap (extendBit false) (allBits n) ++ listMap (extendBit true) (allBits n)

def extendFinMap {n M : Nat} (v : Fin M) (g : Fin n → Fin M) : Fin (n + 1) → Fin M :=
  fun i =>
    match i with
    | ⟨0, _⟩ => v
    | ⟨k + 1, hk⟩ => g ⟨k, Nat.lt_of_succ_lt_succ hk⟩

def allFinMaps : (n M : Nat) → List (Fin n → Fin M)
  | 0, _ => [fun i => Fin.elim0 i]
  | n + 1, M =>
    listFlatMap (fun v => listMap (extendFinMap v) (allFinMaps n M)) (allFin M)

def flipBlock {n : Nat} (x : Bits n) (B : Fin n → Bool) : Bits n :=
  fun i =>
    match B i with
    | true => !(x i)
    | false => x i

def DisjointBlocks {n : Nat} (B1 B2 : Fin n → Bool) : Prop :=
  ∀ i : Fin n, B1 i = false ∨ B2 i = false

def PairwiseDisjoint {n : Nat} : List (Fin n → Bool) → Prop
  | [] => True
  | B :: Bs => (∀ B', InList B' Bs → DisjointBlocks B B') ∧ PairwiseDisjoint Bs

def SensitiveBlocksAt {n : Nat} (f : BoolFn n) (x : Bits n) (Bs : List (Fin n → Bool)) : Prop :=
  PairwiseDisjoint Bs ∧ ∀ B, InList B Bs → f (flipBlock x B) ≠ f x

def blocksOfColoring {n : Nat} (col : Fin n → Fin (n + 1)) : List (Fin n → Bool) :=
  listMap (fun b : Fin n => fun i : Fin n => Nat.beq (col i).1 b.1) (allFin n)

def sensitiveFromColoring {n : Nat} (f : BoolFn n) (x : Bits n)
    (col : Fin n → Fin (n + 1)) : List (Fin n → Bool) :=
  listFilter (fun B => !(Bool.beq (f (flipBlock x B)) (f x))) (blocksOfColoring col)

/-- Constructive block sensitivity `bs(f)` over `{0, 1}^n` (`0 Classical.choice`, `0 Nat.sub`). -/
def blockSensitivity {n : Nat} (f : BoolFn n) : Nat :=
  listMax (listFlatMap (fun x =>
    listMap (fun col => (sensitiveFromColoring f x col).length) (allFinMaps n (n + 1))) (allBits n))

/-- Deterministic Boolean query decision tree over `n` input bits. -/
inductive DTree (n : Nat) where
  | leaf (val : Bool) : DTree n
  | branch (var : Fin n) (low high : DTree n) : DTree n

def evalDTree {n : Nat} : DTree n → Bits n → Bool
  | .leaf b, _ => b
  | .branch i lo hi, x =>
    match x i with
    | false => evalDTree lo x
    | true => evalDTree hi x

def depth {n : Nat} : DTree n → Nat
  | .leaf _ => 0
  | .branch _ lo hi => 1 + natMax (depth lo) (depth hi)

def Computes {n : Nat} (t : DTree n) (f : BoolFn n) : Prop :=
  ∀ x : Bits n, evalDTree t x = f x

def computesBool {n : Nat} (t : DTree n) (f : BoolFn n) : Bool :=
  listAll (fun x => Bool.beq (evalDTree t x) (f x)) (allBits n)

def allDTreesAtMost (n : Nat) : Nat → List (DTree n)
  | 0 => [.leaf false, .leaf true]
  | d + 1 =>
    let sub := allDTreesAtMost n d
    sub ++ listFlatMap (fun i =>
      listFlatMap (fun lo =>
        listMap (fun hi => DTree.branch i lo hi) sub) sub) (allFin n)

def hasDTreeOfDepthBool {n : Nat} (f : BoolFn n) (d : Nat) : Bool :=
  listAny (fun t => computesBool t f) (allDTreesAtMost n d)

def firstTrueAux (pred : Nat → Bool) : Nat → Nat → Nat
  | 0, curr => curr
  | fuel + 1, curr =>
    match pred curr with
    | true => curr
    | false => firstTrueAux pred fuel (curr + 1)

/-- Constructive deterministic decision-tree query complexity `queryDepth f`. -/
def queryDepth {n : Nat} (f : BoolFn n) : Nat :=
  firstTrueAux (hasDTreeOfDepthBool f) n 0

/-- Deterministic two-party communication protocol over input domains `X` and `Y`. -/
inductive Protocol (X Y : Type) where
  | leaf (out : Bool) : Protocol X Y
  | alice (send : X → Bool) (onZero onOne : Protocol X Y) : Protocol X Y
  | bob (send : Y → Bool) (onZero onOne : Protocol X Y) : Protocol X Y

def evalProtocol {X Y : Type} : Protocol X Y → X → Y → Bool
  | .leaf b, _, _ => b
  | .alice s lo hi, x, y =>
    match s x with
    | false => evalProtocol lo x y
    | true => evalProtocol hi x y
  | .bob s lo hi, x, y =>
    match s y with
    | false => evalProtocol lo x y
    | true => evalProtocol hi x y

def cost {X Y : Type} : Protocol X Y → Nat
  | .leaf _ => 0
  | .alice _ lo hi => 1 + natMax (cost lo) (cost hi)
  | .bob _ lo hi => 1 + natMax (cost lo) (cost hi)

def ComputesMatrix {X Y : Type} (P : Protocol X Y) (M : X → Y → Bool) : Prop :=
  ∀ (x : X) (y : Y), evalProtocol P x y = M x y

/-- Explicit monochromatic combinatorial rectangle on `Fin X × Fin Y`. -/
structure MonoRect (X Y : Nat) where
  inA : Fin X → Bool
  inB : Fin Y → Bool
  color : Bool

def inRect {X Y : Nat} (R : MonoRect X Y) (x : Fin X) (y : Fin Y) : Bool :=
  R.inA x && R.inB y

def CoversAndMono {X Y : Nat} (M : Fin X → Fin Y → Bool) (Rs : List (MonoRect X Y)) : Prop :=
  (∀ (x : Fin X) (y : Fin Y), ∃ R, InList R Rs ∧ inRect R x y = true) ∧
  (∀ R, InList R Rs → ∀ (x : Fin X) (y : Fin Y), inRect R x y = true → M x y = R.color)

def coversAndMonoBool {X Y : Nat} (M : Fin X → Fin Y → Bool) (Rs : List (MonoRect X Y)) : Bool :=
  listAll (fun x =>
    listAll (fun y => listAny (fun R => inRect R x y) Rs) (allFin Y)) (allFin X) &&
  listAll (fun R =>
    listAll (fun x =>
      listAll (fun y =>
        match inRect R x y with
        | false => true
        | true => Bool.beq (M x y) R.color) (allFin Y)) (allFin X)) Rs

def allMonoRects (X Y : Nat) : List (MonoRect X Y) :=
  listFlatMap (fun a =>
    listFlatMap (fun b =>
      [{ inA := a, inB := b, color := false }, { inA := a, inB := b, color := true }])
      (allBits Y)) (allBits X)

def allListsOfLen {α : Type} (pool : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => listFlatMap (fun r => listMap (fun rs => r :: rs) (allListsOfLen pool k)) pool

def anyUpTo (pred : Nat → Bool) : Nat → Bool
  | 0 => pred 0
  | k + 1 => anyUpTo pred k || pred (k + 1)

def hasRectCoverAtMostBool {X Y : Nat} (M : Fin X → Fin Y → Bool) (k : Nat) : Bool :=
  anyUpTo (fun m => listAny (coversAndMonoBool M) (allListsOfLen (allMonoRects X Y) m)) k

/-- Constructive monochromatic rectangle decomposition rank `rectRank M`. -/
def rectRank {X Y : Nat} (M : Fin X → Fin Y → Bool) : Nat :=
  firstTrueAux (hasRectCoverAtMostBool M) (X * Y) 0

def UniqueList {α : Type} : List α → Prop
  | [] => True
  | x :: xs => (∀ y, InList y xs → x ≠ y) ∧ UniqueList xs

/-- Monochromatic `c`-fooling set for communication matrix `M : Fin X → Fin Y → Bool`. -/
def IsFoolingSet {X Y : Nat} (M : Fin X → Fin Y → Bool) (c : Bool)
    (S : List (Fin X × Fin Y)) : Prop :=
  UniqueList S ∧
  (∀ p, InList p S → M p.1 p.2 = c) ∧
  (∀ p, InList p S → ∀ q, InList q S → p ≠ q → (M p.1 q.2 ≠ c ∨ M q.1 p.2 ≠ c))

def blockEqMatrix : Fin 4 → Fin 4 → Bool :=
  fun x y => Bool.beq (Nat.ble 2 x.1) (Nat.ble 2 y.1)

/-- Two-party finite communication gadget `g : Fin xCard × Fin yCard → Bool`. -/
structure Gadget where
  xCard : Nat
  yCard : Nat
  eval : Fin xCard → Fin yCard → Bool

abbrev GadgetX (n : Nat) (g : Gadget) := Fin n → Fin g.xCard
abbrev GadgetY (n : Nat) (g : Gadget) := Fin n → Fin g.yCard

def compose {n : Nat} (f : BoolFn n) (g : Gadget) (x : GadgetX n g) (y : GadgetY n g) : Bool :=
  f (fun i => g.eval (x i) (y i))

def SameMonoRect {X Y : Type} (M : X → Y → Bool) (p q : X × Y) : Prop :=
  M p.1 p.2 = M q.1 q.2 ∧ M p.1 q.2 = M p.1 p.2 ∧ M q.1 p.2 = M p.1 p.2

/-- Constructive query-to-communication simulation certificate for lifting `f` by `g`:
    enforces positive bit-scale (`scale ≥ 1`), surjective `0/1` gadget fibers (rejecting
    constant gadgets `#n31` / `K31`), a verified decision tree `upperTree` for `f`, and
    a `2 ^ (witnessDepth * scale)` transcript-separated fooling family on `compose f g`. -/
structure SimulationCert {n : Nat} (g : Gadget) (f : BoolFn n) where
  scale : Nat
  scalePos : 1 ≤ scale
  zeroX : Fin g.xCard
  zeroY : Fin g.yCard
  zeroEval : g.eval zeroX zeroY = false
  oneX : Fin g.xCard
  oneY : Fin g.yCard
  oneEval : g.eval oneX oneY = true
  witnessDepth : Nat
  upperTree : DTree n
  upperComputes : Computes upperTree f
  upperDepthLe : depth upperTree ≤ witnessDepth
  foolingFamily : Fin (2 ^ (witnessDepth * scale)) → GadgetX n g × GadgetY n g
  transcriptSeparated :
    ∀ u v : Fin (2 ^ (witnessDepth * scale)),
      u ≠ v → ¬ SameMonoRect (compose f g) (foolingFamily u) (foolingFamily v)

def orFn {n : Nat} (x : Bits n) : Bool :=
  listAny x (allFin n)

/-- Concrete 2-bit Inequality Gadget `NEQ_2 : Fin 4 × Fin 4 → Bool` (`scale = 2`). -/
def neq2Gadget : Gadget where
  xCard := 4
  yCard := 4
  eval := fun x y => !(Nat.beq x.1 y.1)

/-- Degenerate `0`-bit constant-`false` gadget (`#n31` / `K31` negative fixture). -/
def constZeroGadget : Gadget where
  xCard := 1
  yCard := 1
  eval := fun _ _ => false

-- ============================================================================
-- PART II: Pillar B — Williams `ACC⁰ → SYM⁺` Multilinear Compiler & Barrier Split
-- ============================================================================

/-- `SYM⁺` circuit on `n` Boolean inputs: arbitrary symmetric outer Boolean predicate
    `outer : Nat → Bool` applied to the count of satisfied `AND`-conjunctions of literals. -/
structure SymPlus (n : Nat) where
  outer : Nat → Bool
  andGates : List (List (Fin n × Bool))

def evalLit {n : Nat} (lit : Fin n × Bool) (x : Bits n) : Bool :=
  match lit.2 with
  | true => x lit.1
  | false => !(x lit.1)

def evalConj {n : Nat} : List (Fin n × Bool) → Bits n → Bool
  | [], _ => true
  | l :: ls, x => evalLit l x && evalConj ls x

def countTrueConjs {n : Nat} : List (List (Fin n × Bool)) → Bits n → Nat
  | [], _ => 0
  | c :: cs, x => boolToNat (evalConj c x) + countTrueConjs cs x

def evalSym {n : Nat} (c : SymPlus n) (x : Bits n) : Bool :=
  c.outer (countTrueConjs c.andGates x)

/-- Multilinear polynomial over `ℤ` represented as a list of `(variable-subset, coeff)` terms. -/
abbrev MultiPoly (n : Nat) := List ((Fin n → Bool) × Int)

def evalSubsetList {n : Nat} (S : Fin n → Bool) (x : Bits n) : List (Fin n) → Int
  | [] => 1
  | i :: is =>
    (match S i with
     | false => 1
     | true => boolToInt (x i)) * evalSubsetList S x is

def evalSubsetMono {n : Nat} (S : Fin n → Bool) (x : Bits n) : Int :=
  evalSubsetList S x (allFin n)

def evalPolyInt {n : Nat} : MultiPoly n → Bits n → Int
  | [], _ => 0
  | (S, c) :: ts, x => c * evalSubsetMono S x + evalPolyInt ts x

def evalPoly {n : Nat} (p : MultiPoly n) (x : Bits n) : Bool :=
  isIntOne (evalPolyInt p x)

def unionSubset {n : Nat} (S1 S2 : Fin n → Bool) : Fin n → Bool :=
  fun i => S1 i || S2 i

def polyAdd {n : Nat} (p q : MultiPoly n) : MultiPoly n :=
  p ++ q

def polyMulTerm {n : Nat} (S1 : Fin n → Bool) (c1 : Int) : MultiPoly n → MultiPoly n
  | [] => []
  | (S2, c2) :: ts => (unionSubset S1 S2, c1 * c2) :: polyMulTerm S1 c1 ts

def polyMul {n : Nat} : MultiPoly n → MultiPoly n → MultiPoly n
  | [], _ => []
  | (S1, c1) :: ts, q => polyMulTerm S1 c1 q ++ polyMul ts q

def compileLit {n : Nat} (lit : Fin n × Bool) : MultiPoly n :=
  match lit.2 with
  | true => [(fun j => Nat.beq j.1 lit.1.1, 1)]
  | false => [(fun _ => false, 1), (fun j => Nat.beq j.1 lit.1.1, -1)]

def compileConj {n : Nat} : List (Fin n × Bool) → MultiPoly n
  | [] => [(fun _ => false, 1)]
  | l :: ls => polyMul (compileLit l) (compileConj ls)

def compileNewton {n : Nat} (g : Nat → Int) : List (MultiPoly n) → MultiPoly n
  | [] => [(fun _ => false, g 0)]
  | p :: ps =>
    polyAdd (compileNewton g ps)
      (polyMul p (compileNewton (fun s => g (s + 1) - g s) ps))

/-- Constructive `SYM⁺ → MultiPoly` Newton forward-difference multilinear compiler over `ℤ`. -/
def compilePoly {n : Nat} (c : SymPlus n) : MultiPoly n :=
  compileNewton (fun s => boolToInt (c.outer s)) (listMap compileConj c.andGates)

def mod3Nat : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | k + 3 => mod3Nat k

/-- Concrete `ACC⁰` `MOD_3`-of-`AND_2` `SymPlus 3` test circuit. -/
def sampleMod3SymPlus : SymPlus 3 where
  outer := fun s => Nat.beq (mod3Nat s) 1
  andGates :=
    [ [(⟨0, Nat.zero_lt_succ 2⟩, true), (⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩, true)]
    , [(⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩, false),
       (⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩, true)]
    , [(⟨0, Nat.zero_lt_succ 2⟩, true),
       (⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩, false)]
    ]

def sumListInt : List Int → Int
  | [] => 0
  | z :: zs => z + sumListInt zs

def sumNatList : List Nat → Nat
  | [] => 0
  | a :: as => a + sumNatList as

def prodIntList : List Int → Int
  | [] => 1
  | a :: as => a * prodIntList as

def sumCubeSym {n : Nat} (c : SymPlus n) : Int :=
  sumListInt (listMap (fun y => boolToInt (evalSym c y)) (allBits n))

def sumCubePoly {n : Nat} (p : MultiPoly n) : Int :=
  sumListInt (listMap (fun y => evalPolyInt p y) (allBits n))

/-- Quantitative Ryan Williams algorithmic-method frame coupling `SymPlus` verifier compilation,
    fast multilinear polynomial evaluation, and explicit runtime savings vs. brute force. -/
structure WilliamsFrame where
  varCount : Nat
  Input : Type
  Witness : Type
  target : Input → Bool
  Small : (Input → Bool) → Prop
  EasyWitness : (Input → Bool) → Prop
  GoodWitness : (Input → Bool) → Witness → Prop
  compileVerifier : Witness → Input → SymPlus varCount
  fastPolySumEstimate : MultiPoly varCount → Int
  compileOverhead : Nat
  fastEvalCost : Nat
  bruteForceBudget : Nat
  sound : Int
  complete : Int
  err : Int
  SimulatesWithin : Nat → (Input → Bool) → Prop

def williamsCappSim (F : WilliamsFrame) (w : F.Witness) (x : F.Input) : Bool :=
  intLtBool (F.sound + F.err) (F.fastPolySumEstimate (compilePoly (F.compileVerifier w x)))

/-- Fast-SAT compiler premises: requires strict quantitative runtime savings
    `compileOverhead + fastEvalCost < bruteForceBudget` (`#n32` / `K32` guard) alongside
    bounded multilinear sum estimation and sound/complete `SymPlus` witness verifiers. -/
structure FastSATCompiler (F : WilliamsFrame) : Prop where
  strictSavings : F.compileOverhead + F.fastEvalCost < F.bruteForceBudget
  polySumErrorBound :
    ∀ p : MultiPoly F.varCount,
      sumCubePoly p - F.err ≤ F.fastPolySumEstimate p ∧
      F.fastPolySumEstimate p ≤ sumCubePoly p + F.err
  scoreGap : F.sound + 2 * F.err < F.complete
  goodWitnessSound :
    ∀ (f : F.Input → Bool) (w : F.Witness) (x : F.Input),
      F.GoodWitness f w → f x = false → sumCubeSym (F.compileVerifier w x) ≤ F.sound
  goodWitnessComplete :
    ∀ (f : F.Input → Bool) (w : F.Witness) (x : F.Input),
      F.GoodWitness f w → f x = true → F.complete ≤ sumCubeSym (F.compileVerifier w x)
  simulatesInSavedCost :
    ∀ w : F.Witness, F.SimulatesWithin (F.compileOverhead + F.fastEvalCost) (williamsCappSim F w)

/-- Compiled CAPP witness simulator achieving strict sub-brute-force budget. -/
structure CAPPWitness (F : WilliamsFrame) : Prop where
  strictSavings : F.compileOverhead + F.fastEvalCost < F.bruteForceBudget
  simulatesGoodWitness :
    ∀ (f : F.Input → Bool) (w : F.Witness),
      F.GoodWitness f w →
        (∀ x : F.Input, williamsCappSim F w x = f x) ∧
        F.SimulatesWithin (F.compileOverhead + F.fastEvalCost) (williamsCappSim F w)

/-- End-to-end inhabited Williams separation bundle (`EasyWitness + FastSATCompiler => ¬Small`). -/
structure CertifiedWilliamsFrame where
  frame : WilliamsFrame
  inhabitedSmallFn : frame.Input → Bool
  smallInhabited : frame.Small inhabitedSmallFn
  nonzeroEstimatorError :
    ∃ p : MultiPoly frame.varCount, frame.fastPolySumEstimate p ≠ sumCubePoly p
  fastCompiler : FastSATCompiler frame
  smallImpliesEasy : ∀ f : frame.Input → Bool, frame.Small f → frame.EasyWitness f
  easyHasGoodWitness :
    ∀ f : frame.Input → Bool, frame.EasyWitness f → ∃ w : frame.Witness, frame.GoodWitness f w
  diagonalHierarchy :
    ∀ (cost : Nat) (sim : frame.Input → Bool),
      cost < frame.bruteForceBudget →
      frame.SimulatesWithin cost sim →
      ∃ x : frame.Input, sim x ≠ frame.target x
  targetNotSmall : ¬ frame.Small frame.target

-- Razborov–Rudich Natural-Proofs Predicates for Puzzle Piece #5 Barrier Separator
abbrev TruthTable (N : Nat) := Fin N
abbrev TruthTableProperty (N : Nat) := TruthTable N → Bool
abbrev CircuitClass (N : Nat) := TruthTable N → Prop

def countTrueTT {N : Nat} (P : TruthTableProperty N) : Nat :=
  sumNatList (listMap (fun f => boolToNat (P f)) (allFin N))

def UsefulAgainst {N : Nat} (P : TruthTableProperty N) (inC : CircuitClass N) : Prop :=
  ∀ f : TruthTable N, inC f → P f = false

def LargeAt {N : Nat} (P : TruthTableProperty N) (q : Nat) : Prop :=
  1 ≤ q ∧ N ≤ q * countTrueTT P

-- ============================================================================
-- PART III: Pillar C — Degree-Indexed Sum-of-Squares Pseudo-Expectations & LDL^T
-- ============================================================================

abbrev Exps (v : Nat) := Fin v → Nat
abbrev SoSPoly (v : Nat) := List (Exps v × Int)

def zeroExps (v : Nat) : Exps v :=
  fun _ => 0

def addExps {v : Nat} (e1 e2 : Exps v) : Exps v :=
  fun i => e1 i + e2 i

def expsEq {v : Nat} (e1 e2 : Exps v) : Bool :=
  listAll (fun i => Nat.beq (e1 i) (e2 i)) (allFin v)

def expsDeg {v : Nat} (e : Exps v) : Nat :=
  sumNatList (listMap e (allFin v))

def sosPolyDeg {v : Nat} : SoSPoly v → Nat
  | [] => 0
  | (e, _) :: ts => natMax (expsDeg e) (sosPolyDeg ts)

def coeffAt {v : Nat} : SoSPoly v → Exps v → Int
  | [], _ => 0
  | (e, c) :: ts, m =>
    (match expsEq e m with
     | true => c
     | false => 0) + coeffAt ts m

/-- Exact formal multivariate polynomial equality in `ℤ[z_0, ..., z_{v-1}]`. -/
def PolyEq {v : Nat} (P Q : SoSPoly v) : Prop :=
  ∀ m : Exps v, coeffAt P m = coeffAt Q m

def sosPolyScale {v : Nat} (k : Int) : SoSPoly v → SoSPoly v
  | [] => []
  | (e, c) :: ts => (e, k * c) :: sosPolyScale k ts

def sosPolyMulTerm {v : Nat} (e1 : Exps v) (c1 : Int) : SoSPoly v → SoSPoly v
  | [] => []
  | (e2, c2) :: ts => (addExps e1 e2, c1 * c2) :: sosPolyMulTerm e1 c1 ts

def sosPolyMul {v : Nat} : SoSPoly v → SoSPoly v → SoSPoly v
  | [], _ => []
  | (e1, c1) :: ts, Q => sosPolyMulTerm e1 c1 Q ++ sosPolyMul ts Q

def evalExpsAt {v : Nat} (e : Exps v) (z : Fin v → Int) : Int :=
  prodIntList (listMap (fun i => (z i) ^ (e i)) (allFin v))

def evalSoSPolyAt {v : Nat} : SoSPoly v → (Fin v → Int) → Int
  | [], _ => 0
  | (e, c) :: ts, z => c * evalExpsAt e z + evalSoSPolyAt ts z

/-- Linear pseudo-expectation functional evaluated on `SoSPoly v` from moment table `μ`. -/
def evalFunctional {v : Nat} (μ : Exps v → Int) : SoSPoly v → Int
  | [] => 0
  | (e, c) :: ts => c * μ e + evalFunctional μ ts

def sumFinInt (r : Nat) (g : Fin r → Int) : Int :=
  sumListInt (listMap g (allFin r))

def basisPoly {v r : Nat} (basis : Fin r → Exps v) (qCoeffs : Fin r → Int) : SoSPoly v :=
  listMap (fun i => (basis i, qCoeffs i)) (allFin r)

/-- Computable denominator-cleared integer `LDL^T` certificate for the truncated moment matrix
    `M_{i, j} = μ(basis_i + basis_j)`: `sCong * M = L * diag(D) * L^T` with `sCong > 0, D ≥ 0`. -/
def validGramLDLTBool {v r : Nat} (μ : Exps v → Int) (basis : Fin r → Exps v)
    (sCong : Int) (L : Fin r → Fin r → Int) (D : Fin r → Int) : Bool :=
  isPosInt sCong &&
  listAll (fun a => !isPosInt (-(D a))) (allFin r) &&
  listAll (fun i =>
    listAll (fun j =>
      decide (sCong * μ (addExps (basis i) (basis j)) =
        sumFinInt r (fun a => D a * L i a * L j a))) (allFin r)) (allFin r)

def ValidGramLDLT {v r : Nat} (μ : Exps v → Int) (basis : Fin r → Exps v)
    (sCong : Int) (L : Fin r → Fin r → Int) (D : Fin r → Int) : Prop :=
  0 < sCong ∧
  (∀ a : Fin r, 0 ≤ D a) ∧
  (∀ i j : Fin r,
    sCong * μ (addExps (basis i) (basis j)) =
      sumFinInt r (fun a => D a * L i a * L j a))

def expandSquares {v : Nat} : List (Int × SoSPoly v) → SoSPoly v
  | [] => []
  | (w, q) :: rest => sosPolyScale w (sosPolyMul q q) ++ expandSquares rest

def expandIdeal {v : Nat} : List (SoSPoly v × SoSPoly v) → SoSPoly v
  | [] => []
  | (m, f) :: rest => sosPolyMul m f ++ expandIdeal rest

/-- Degree-`d` Sum-of-Squares / Positivstellensatz refutation of `axioms`:
    `-refScale = ∑ w_j q_j^2 + ∑ m_i f_i` with `refScale > 0`, `w_j ≥ 0`,
    `2 * deg(q_j) ≤ d`, and `deg(m_i) + deg(f_i) ≤ d`. -/
structure SoSRefutation {v : Nat} (d : Nat) (axioms : List (SoSPoly v)) where
  refScale : Int
  refScalePos : 0 < refScale
  squares : List (Int × SoSPoly v)
  squaresValid : ∀ wq, InList wq squares → 0 ≤ wq.1 ∧ sosPolyDeg wq.2 * 2 ≤ d
  idealTerms : List (SoSPoly v × SoSPoly v)
  idealValid : ∀ mf, InList mf idealTerms → InList mf.2 axioms ∧ sosPolyDeg mf.1 + sosPolyDeg mf.2 ≤ d
  refutationEq : PolyEq [(zeroExps v, -refScale)] (expandSquares squares ++ expandIdeal idealTerms)

def varExp3 (idx : Nat) (pow : Nat) : Exps 3 :=
  fun i =>
    match Nat.beq i.1 idx with
    | true => pow
    | false => 0

def pairExp3 (i1 i2 : Nat) : Exps 3 :=
  fun i =>
    (match Nat.beq i.1 i1 with | true => 1 | false => 0) +
    (match Nat.beq i.1 i2 with | true => 1 | false => 0)

/-- Unsatisfiable 3-spin XOR-2 / Parity-Cut polynomial system over `z_0, z_1, z_2`:
    `z_0^2 - 1 = 0`, `z_1^2 - 1 = 0`, `z_2^2 - 1 = 0`, and `2(z_0 z_1 + z_1 z_2 + z_2 z_0) + 3 = 0`. -/
def parityXor2Axioms : List (SoSPoly 3) :=
  [ [(varExp3 0 2, 1), (zeroExps 3, -1)]
  , [(varExp3 1 2, 1), (zeroExps 3, -1)]
  , [(varExp3 2 2, 1), (zeroExps 3, -1)]
  , [(pairExp3 0 1, 2), (pairExp3 1 2, 2), (pairExp3 0 2, 2), (zeroExps 3, 3)]
  ]

def deg1Basis3 : Fin 4 → Exps 3 :=
  fun u =>
    match u.1 with
    | 0 => zeroExps 3
    | 1 => varExp3 0 1
    | 2 => varExp3 1 1
    | _ => varExp3 2 1

/-- Denominator-cleared (`d_0 = 2`) degree-2 pseudo-expectation for `parityXor2Axioms`:
    `E[1] = 2`, `E[z_i] = 0`, `E[z_i^2] = 2`, `E[z_i z_j] = -1` (`i ≠ j`). -/
def parityXor2Moments (e : Exps 3) : Int :=
  match expsEq e (zeroExps 3) with
  | true => 2
  | false =>
    match expsEq e (varExp3 0 2) || expsEq e (varExp3 1 2) || expsEq e (varExp3 2 2) with
    | true => 2
    | false =>
      match expsEq e (pairExp3 0 1) || expsEq e (pairExp3 1 2) || expsEq e (pairExp3 0 2) with
      | true => -1
      | false => 0

def parityXor2FactorL : Fin 4 → Fin 4 → Int :=
  fun i a =>
    match i.1, a.1 with
    | 0, 0 => 1
    | 1, 1 => 2
    | 2, 1 => -1
    | 2, 2 => 1
    | 3, 1 => -1
    | 3, 2 => -1
    | 3, 3 => 1
    | _, _ => 0

def parityXor2PivotsD : Fin 4 → Int :=
  fun a =>
    match a.1 with
    | 0 => 4
    | 1 => 1
    | 2 => 3
    | _ => 0

/-- Adversarial over-correlated moment table (`E[1]=3, E[z_i^2]=3, E[z_i z_j]=-2`) whose
    `LDL^T` factorization requires a negative pivot `D_3 = -15 < 0`. -/
def mutantNegPivotMoments (e : Exps 3) : Int :=
  match expsEq e (zeroExps 3) with
  | true => 3
  | false =>
    match expsEq e (varExp3 0 2) || expsEq e (varExp3 1 2) || expsEq e (varExp3 2 2) with
    | true => 3
    | false =>
      match expsEq e (pairExp3 0 1) || expsEq e (pairExp3 1 2) || expsEq e (pairExp3 0 2) with
      | true => -2
      | false => 0

def mutantNegPivotPivotsD : Fin 4 → Int :=
  fun a =>
    match a.1 with
    | 0 => 9
    | 1 => 1
    | 2 => 5
    | _ => -15

-- ============================================================================
-- PART IV: Fifteen Public Theorems (`Challenge.lean` <-> `Solution.lean`)
-- ============================================================================

/-- Theorem 1 (`W23A.GadgetLifting.bs_le_depth`):
    Constructive block sensitivity `blockSensitivity f` never exceeds decision-tree depth. -/
theorem bs_le_depth {n : Nat} (f : BoolFn n) (t : DTree n) (h : Computes t f) :
    blockSensitivity f ≤ depth t := by
  sorry

/-- Theorem 2 (`W23A.GadgetLifting.protocol_rank_bound`):
    Every deterministic protocol `P` computing matrix `M` induces an explicit monochromatic
    rectangle cover of size `≤ 2 ^ cost P`, so `rectRank M ≤ 2 ^ cost P`. -/
theorem protocol_rank_bound {X Y : Nat} (P : Protocol (Fin X) (Fin Y))
    (M : Fin X → Fin Y → Bool) (h : ComputesMatrix P M) :
    rectRank M ≤ 2 ^ cost P := by
  sorry

/-- Theorem 3 (`W23A.GadgetLifting.fooling_set_le_rectRank`):
    Every monochromatic fooling set `S` for `M` bounds `S.length ≤ rectRank M` (and complementary
    `true`/`false` fooling sets sum to `S1.length + S0.length ≤ rectRank M`), pinning
    `rectRank blockEqMatrix = 4`. -/
theorem fooling_set_le_rectRank :
    (∀ {X Y : Nat} (M : Fin X → Fin Y → Bool) (c : Bool) (S : List (Fin X × Fin Y)),
      IsFoolingSet M c S → S.length ≤ rectRank M) ∧
    (∀ {X Y : Nat} (M : Fin X → Fin Y → Bool) (S1 S0 : List (Fin X × Fin Y)),
      IsFoolingSet M true S1 → IsFoolingSet M false S0 → S1.length + S0.length ≤ rectRank M) ∧
    rectRank blockEqMatrix = 4 := by
  sorry

/-- Theorem 4 (`W23A.GadgetLifting.gadget_lift`):
    Every `SimulationCert g f` lifts `queryDepth f` into deterministic communication cost
    with multiplicative factor `H.scale`: `queryDepth f * H.scale ≤ cost P`. -/
theorem gadget_lift {n : Nat} (g : Gadget) (f : BoolFn n) (H : SimulationCert g f)
    (P : Protocol (GadgetX n g) (GadgetY n g)) (h : ComputesMatrix P (compose f g)) :
    queryDepth f * H.scale ≤ cost P := by
  sorry

/-- Theorem 5 (`W23A.GadgetLifting.neq2_or_concrete_gadget_lift`):
    For every `n : Nat`, `blockSensitivity (orFn (n := n)) = n`, `queryDepth (orFn (n := n)) = n`,
    and `neq2Gadget` admits an inhabited `scale = 2` `SimulationCert` forcing `2 * n ≤ cost P`
    for every protocol `P` computing `compose orFn neq2Gadget`. -/
theorem neq2_or_concrete_gadget_lift (n : Nat) :
    blockSensitivity (orFn (n := n)) = n ∧
    queryDepth (orFn (n := n)) = n ∧
    ∃ H : SimulationCert neq2Gadget (orFn (n := n)),
      H.scale = 2 ∧
      ∀ P : Protocol (GadgetX n neq2Gadget) (GadgetY n neq2Gadget),
        ComputesMatrix P (compose (orFn (n := n)) neq2Gadget) →
          2 * n ≤ cost P := by
  sorry

/-- Theorem 6 (`#n31` / `K31` Degenerate Constant `0`-Bit Gadget Rejection):
    No `SimulationCert` exists for the constant `0`-bit gadget `constZeroGadget` on `orFn n`
    (nor can any `SimulationCert` have `scale = 0`), while `compose (orFn (n + 1)) constZeroGadget`
    is computed at `cost = 0` despite `queryDepth (orFn (n + 1)) = n + 1 ≥ 1`. -/
theorem k31_constant_zero_bit_gadget_lift_rejected (n : Nat) :
    (SimulationCert constZeroGadget (orFn (n := n)) → False) ∧
    (∀ (g : Gadget) (f : BoolFn n) (H : SimulationCert g f), H.scale ≠ 0) ∧
    (∃ P : Protocol (GadgetX (n + 1) constZeroGadget) (GadgetY (n + 1) constZeroGadget),
      ComputesMatrix P (compose (orFn (n := n + 1)) constZeroGadget) ∧
      cost P = 0 ∧
      1 ≤ queryDepth (orFn (n := n + 1))) := by
  sorry

/-- Theorem 7 (`W23A.WilliamsCompiler.sym_eval_poly_int_exact`):
    The Newton forward-difference `SYM⁺` multilinear compiler produces an exact `{0, 1}`-valued
    multilinear polynomial over `ℤ` agreeing with `boolToInt (evalSym c x)` on all `x ∈ {0, 1}^n`,
    and preserves full Boolean-cube acceptance counts (`sumCubePoly (compilePoly c) = sumCubeSym c`). -/
theorem sym_eval_poly_int_exact {n : Nat} (c : SymPlus n) :
    (∀ x : Bits n, evalPolyInt (compilePoly c) x = boolToInt (evalSym c x)) ∧
    sumCubePoly (compilePoly c) = sumCubeSym c := by
  sorry

/-- Theorem 8 (`W23A.WilliamsCompiler.sym_eval_correct`):
    Boolean evaluation of `compilePoly c` equals `evalSym c` for every `SymPlus n` circuit,
    including the concrete `ACC⁰` `MOD_3`-of-`AND_2` circuit `sampleMod3SymPlus`. -/
theorem sym_eval_correct {n : Nat} (c : SymPlus n) (x : Bits n) :
    evalPoly (compilePoly c) x = evalSym c x := by
  sorry

/-- Theorem 9 (`W23A.WilliamsCompiler.compile_capp`):
    Any `FastSATCompiler F` compiles via `compilePoly` into a verified sub-brute-force
    `CAPPWitness F` preserving `compileOverhead + fastEvalCost < bruteForceBudget`. -/
theorem compile_capp (F : WilliamsFrame) (h : FastSATCompiler F) :
    CAPPWitness F := by
  sorry

/-- Theorem 10 (`W23A.WilliamsCompiler.compiler_nonvacuous`):
    Exhibits an inhabited `CertifiedWilliamsFrame` over `varCount = 3` (`bruteForceBudget = 8`,
    `compileOverhead + fastEvalCost = 5 < 8`, `err = 1 > 0`, nonempty `Small`, `¬ Small target`). -/
theorem compiler_nonvacuous :
    Nonempty CertifiedWilliamsFrame := by
  sorry

/-- Theorem 11 (`#n32` / `K32` Exponential-Blowup Compilation Rejection):
    Exhibits an exponential-blowup `WilliamsFrame` whose `SymPlus` verifiers satisfy
    `sym_eval_correct` on every input, yet `compileOverhead ≥ bruteForceBudget` causes both
    `FastSATCompiler` and `CAPPWitness` to reject it. -/
theorem k32_exponential_blowup_compiler_rejected :
    ∃ F : WilliamsFrame,
      F.bruteForceBudget ≤ F.compileOverhead ∧
      (∀ (w : F.Witness) (x : F.Input) (y : Bits F.varCount),
        evalPoly (compilePoly (F.compileVerifier w x)) y = evalSym (F.compileVerifier w x) y) ∧
      ¬ FastSATCompiler F ∧
      ¬ CAPPWitness F := by
  sorry

/-- Theorem 12 (Puzzle Piece #5 — Honest Meta-Complexity Barrier Separator):
    `FastSATCompiler` premises + `UsefulAgainst` + truth-table non-triviality do NOT entail
    Razborov–Rudich `1/q`-largeness (`LargeAt P q` fails for all `q ≤ 15` on `N = 16`). -/
theorem fast_sat_compiler_does_not_force_largeness :
    ∃ (W : CertifiedWilliamsFrame) (P : TruthTableProperty 16) (inC : CircuitClass 16),
      FastSATCompiler W.frame ∧
      UsefulAgainst P inC ∧
      (∃ f : TruthTable 16, P f = true) ∧
      ∀ q : Nat, q ≤ 15 → ¬ LargeAt P q := by
  sorry

/-- Theorem 13 (`W23A.SoSPseudoExpectation.gram_ldlt_certifies_sos_square_nonneg`):
    Any denominator-cleared integer `LDL^T` moment-matrix certificate (`ValidGramLDLT`) guarantees
    `0 ≤ evalFunctional μ (sosPolyMul q q)` for every polynomial `q` supported on `basis`. -/
theorem gram_ldlt_certifies_sos_square_nonneg {v r : Nat}
    (μ : Exps v → Int) (basis : Fin r → Exps v)
    (sCong : Int) (L : Fin r → Fin r → Int) (D : Fin r → Int)
    (hCert : ValidGramLDLT μ basis sCong L D) (qCoeffs : Fin r → Int) :
    0 ≤ evalFunctional μ (sosPolyMul (basisPoly basis qCoeffs) (basisPoly basis qCoeffs)) := by
  sorry

/-- Theorem 14 (`W23A.SoSPseudoExpectation.pseudoExpect_sos_refutation_impossible`):
    Choice-free degree-`d` Sum-of-Squares / Positivstellensatz pseudo-expectation soundness:
    if `E[1] > 0`, `E[q^2] ≥ 0` for `2 * deg(q) ≤ d`, and `E[m * f] = 0` for `f ∈ axioms` with
    `deg(m) + deg(f) ≤ d`, then no degree-`d` `SoSRefutation d axioms` exists. -/
theorem pseudoExpect_sos_refutation_impossible {v : Nat} (d : Nat)
    (axioms : List (SoSPoly v)) (μ : Exps v → Int)
    (hNorm : 0 < evalFunctional μ [(zeroExps v, 1)])
    (hSquares : ∀ q : SoSPoly v, sosPolyDeg q * 2 ≤ d → 0 ≤ evalFunctional μ (sosPolyMul q q))
    (hIdeal : ∀ (m f : SoSPoly v),
      InList f axioms → sosPolyDeg m + sosPolyDeg f ≤ d → evalFunctional μ (sosPolyMul m f) = 0) :
    SoSRefutation d axioms → False := by
  sorry

/-- Theorem 15 (Unsatisfiable 3-Spin XOR-2 Degree-2 SoS Lower Bound & Negative-Pivot Rejection):
    `parityXor2Axioms` is strictly unsatisfiable over `ℤ^3`, passes `validGramLDLTBool = true`
    (`sCong = 2, D = [4, 1, 3, 0]`), and admits NO degree-2 `SoSRefutation`; conversely, the
    negative-pivot mutation `mutantNegPivotPivotsD` is rejected by `validGramLDLTBool = false`
    and assigns negative value `-3 < 0` to `(z_0 + z_1 + z_2)^2`. -/
theorem parity_xor2_degree2_sos_and_negative_pivot_witness :
    (∀ z : Fin 3 → Int, ¬ (∀ f, InList f parityXor2Axioms → evalSoSPolyAt f z = 0)) ∧
    validGramLDLTBool parityXor2Moments deg1Basis3 2 parityXor2FactorL parityXor2PivotsD = true ∧
    (SoSRefutation 2 parityXor2Axioms → False) ∧
    validGramLDLTBool mutantNegPivotMoments deg1Basis3 3 parityXor2FactorL mutantNegPivotPivotsD = false ∧
    evalFunctional mutantNegPivotMoments
      (sosPolyMul [(varExp3 0 1, 1), (varExp3 1 1, 1), (varExp3 2 1, 1)]
                  [(varExp3 0 1, 1), (varExp3 1 1, 1), (varExp3 2 1, 1)]) = -3 := by
  sorry

end QueryLiftingWilliamsAndSoS
