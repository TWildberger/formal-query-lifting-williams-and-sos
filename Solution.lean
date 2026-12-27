/-
  Solution.lean — Track W23A (`w23a_formal_query_lifting_and_williams_acc0`)
  Choice-Free Pure-`Init` Lean v4.36.0 Complete Formal Proofs (`0 sorry`, `0 Classical.choice`,
  `0 native_decide`, `0 Nat.sub`, `permitted_axioms = ["propext", "Quot.sound"]`).
-/
module

prelude
public import Init.Data.Fin.Basic
public import Init.Data.List.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Int.Pow
import Init.Data.Fin.Lemmas
import Init.Data.List.Lemmas
import Init.Omega
import Init.TacticsExtra
import Init.RCases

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

def blockSensitivity {n : Nat} (f : BoolFn n) : Nat :=
  listMax (listFlatMap (fun x =>
    listMap (fun col => (sensitiveFromColoring f x col).length) (allFinMaps n (n + 1))) (allBits n))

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

def queryDepth {n : Nat} (f : BoolFn n) : Nat :=
  firstTrueAux (hasDTreeOfDepthBool f) n 0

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

def rectRank {X Y : Nat} (M : Fin X → Fin Y → Bool) : Nat :=
  firstTrueAux (hasRectCoverAtMostBool M) (X * Y) 0

def UniqueList {α : Type} : List α → Prop
  | [] => True
  | x :: xs => (∀ y, InList y xs → x ≠ y) ∧ UniqueList xs

def IsFoolingSet {X Y : Nat} (M : Fin X → Fin Y → Bool) (c : Bool)
    (S : List (Fin X × Fin Y)) : Prop :=
  UniqueList S ∧
  (∀ p, InList p S → M p.1 p.2 = c) ∧
  (∀ p, InList p S → ∀ q, InList q S → p ≠ q → (M p.1 q.2 ≠ c ∨ M q.1 p.2 ≠ c))

def blockEqMatrix : Fin 4 → Fin 4 → Bool :=
  fun x y => Bool.beq (Nat.ble 2 x.1) (Nat.ble 2 y.1)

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

def neq2Gadget : Gadget where
  xCard := 4
  yCard := 4
  eval := fun x y => !(Nat.beq x.1 y.1)

def constZeroGadget : Gadget where
  xCard := 1
  yCard := 1
  eval := fun _ _ => false

-- ============================================================================
-- PART II: Pillar B — Williams `ACC⁰ → SYM⁺` Multilinear Compiler & Barrier Split
-- ============================================================================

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

def compilePoly {n : Nat} (c : SymPlus n) : MultiPoly n :=
  compileNewton (fun s => boolToInt (c.outer s)) (listMap compileConj c.andGates)

def mod3Nat : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | k + 3 => mod3Nat k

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

structure CAPPWitness (F : WilliamsFrame) : Prop where
  strictSavings : F.compileOverhead + F.fastEvalCost < F.bruteForceBudget
  simulatesGoodWitness :
    ∀ (f : F.Input → Bool) (w : F.Witness),
      F.GoodWitness f w →
        (∀ x : F.Input, williamsCappSim F w x = f x) ∧
        F.SimulatesWithin (F.compileOverhead + F.fastEvalCost) (williamsCappSim F w)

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

def evalFunctional {v : Nat} (μ : Exps v → Int) : SoSPoly v → Int
  | [] => 0
  | (e, c) :: ts => c * μ e + evalFunctional μ ts

def sumFinInt (r : Nat) (g : Fin r → Int) : Int :=
  sumListInt (listMap g (allFin r))

def basisPoly {v r : Nat} (basis : Fin r → Exps v) (qCoeffs : Fin r → Int) : SoSPoly v :=
  listMap (fun i => (basis i, qCoeffs i)) (allFin r)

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
-- PRIVATE PROOF INFRASTRUCTURE (`0 Classical.choice`, `0 Nat.sub`, `0 sorry`)
-- ============================================================================

private theorem nat_ble_true {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

private theorem nat_ble_false {a b : Nat} (h : Nat.ble a b = false) : b < a :=
  Nat.lt_of_not_le (fun hab => Bool.noConfusion (Eq.trans (Nat.ble_eq_true_of_le hab).symm h))

private theorem nat_lt_of_lt_succ_of_ne {a b : Nat} (hlt : a < b + 1) (hne : a ≠ b) : a < b := by
  match h : Nat.ble b a with
  | false => exact nat_ble_false h
  | true =>
    have hge : b ≤ a := nat_ble_true h
    have heq : a = b := Nat.le_antisymm (Nat.le_of_lt_succ hlt) hge
    exact False.elim (hne heq)

private theorem nat_succ_le_of_le_of_ne {a b : Nat} (hle : a ≤ b) (hne : a ≠ b) : a + 1 ≤ b := by
  match h : Nat.ble (a + 1) b with
  | true => exact nat_ble_true h
  | false =>
    have hlt : b < a + 1 := nat_ble_false h
    have heq : a = b := Nat.le_antisymm hle (Nat.le_of_lt_succ hlt)
    exact False.elim (hne heq)

private theorem nat_beq_true {a b : Nat} (h : Nat.beq a b = true) : a = b :=
  Nat.eq_of_beq_eq_true h

private theorem nat_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro hab
  subst hab
  exact Bool.noConfusion (Eq.trans (Nat.beq_refl a).symm h)

private theorem nat_beq_of_eq {a b : Nat} (h : a = b) : Nat.beq a b = true := by
  subst h
  exact Nat.beq_refl a

private theorem nat_beq_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  match hb : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (h (nat_beq_true hb))

private theorem bool_beq_true {a b : Bool} (h : Bool.beq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h

private theorem bool_beq_false {a b : Bool} (h : Bool.beq a b = false) : a ≠ b := by
  cases a <;> cases b <;> intro heq <;> first | exact Bool.noConfusion heq | exact Bool.noConfusion h

private theorem bool_beq_of_eq {a b : Bool} (h : a = b) : Bool.beq a b = true := by
  subst h
  cases a <;> rfl

private theorem bool_and_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | exact Bool.noConfusion h

private theorem bool_and_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]
  rfl

private theorem bool_or_true {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a
  · exact Or.inr h
  · exact Or.inl rfl

private theorem natMax_ge_left (a b : Nat) : a ≤ natMax a b := by
  unfold natMax
  match h : Nat.ble a b with
  | true => exact nat_ble_true h
  | false => exact Nat.le_refl a

private theorem natMax_ge_right (a b : Nat) : b ≤ natMax a b := by
  unfold natMax
  match h : Nat.ble a b with
  | true => exact Nat.le_refl b
  | false => exact Nat.le_of_lt (nat_ble_false h)

private theorem natMax_le {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : natMax a b ≤ c := by
  unfold natMax
  match Nat.ble a b with
  | true => exact hb
  | false => exact ha

private theorem listMax_le {xs : List Nat} {B : Nat}
    (h : ∀ x, InList x xs → x ≤ B) : listMax xs ≤ B := by
  induction xs with
  | nil => exact Nat.zero_le B
  | cons x rest ih =>
    unfold listMax
    exact natMax_le (h x (Or.inl rfl)) (ih (fun y hy => h y (Or.inr hy)))

private theorem le_listMax_of_inList {x : Nat} {xs : List Nat}
    (h : InList x xs) : x ≤ listMax xs := by
  induction xs with
  | nil => exact False.elim h
  | cons y rest ih =>
    unfold listMax
    cases h with
    | inl hxy =>
      subst hxy
      exact natMax_ge_left x (listMax rest)
    | inr hrest =>
      exact Nat.le_trans (ih hrest) (natMax_ge_right y (listMax rest))

private theorem inList_append_iff {α : Type} {x : α} {as bs : List α} :
    InList x (as ++ bs) ↔ (InList x as ∨ InList x bs) := by
  induction as with
  | nil =>
    refine ⟨fun h => Or.inr h, fun h => ?_⟩
    cases h with
    | inl h0 => exact False.elim h0
    | inr h1 => exact h1
  | cons a rest ih =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h with
      | inl ha => exact Or.inl (Or.inl ha)
      | inr hr =>
        cases ih.mp hr with
        | inl h1 => exact Or.inl (Or.inr h1)
        | inr h2 => exact Or.inr h2
    · cases h with
      | inl h1 =>
        cases h1 with
        | inl ha => exact Or.inl ha
        | inr hr => exact Or.inr (ih.mpr (Or.inl hr))
      | inr h2 => exact Or.inr (ih.mpr (Or.inr h2))

private theorem inList_map_of {α β : Type} (f : α → β) {x : α} {xs : List α}
    (h : InList x xs) : InList (f x) (listMap f xs) := by
  induction xs with
  | nil => exact False.elim h
  | cons y rest ih =>
    cases h with
    | inl hxy =>
      subst hxy
      exact Or.inl rfl
    | inr hr => exact Or.inr (ih hr)

private theorem inList_map_elim {α β : Type} {f : α → β} {y : β} {xs : List α}
    (h : InList y (listMap f xs)) : ∃ x, InList x xs ∧ f x = y := by
  induction xs with
  | nil => exact False.elim h
  | cons x rest ih =>
    cases h with
    | inl hy => exact ⟨x, Or.inl rfl, hy.symm⟩
    | inr hr =>
      rcases ih hr with ⟨z, hz, hfz⟩
      exact ⟨z, Or.inr hz, hfz⟩

private theorem inList_flatMap_of {α β : Type} (f : α → List β) {x : α} {y : β} {xs : List α}
    (hx : InList x xs) (hy : InList y (f x)) : InList y (listFlatMap f xs) := by
  induction xs with
  | nil => exact False.elim hx
  | cons a rest ih =>
    unfold listFlatMap
    cases hx with
    | inl hxa =>
      subst hxa
      exact inList_append_iff.mpr (Or.inl hy)
    | inr hr =>
      exact inList_append_iff.mpr (Or.inr (ih hr))

private theorem inList_flatMap_elim {α β : Type} {f : α → List β} {y : β} {xs : List α}
    (h : InList y (listFlatMap f xs)) : ∃ x, InList x xs ∧ InList y (f x) := by
  induction xs with
  | nil => exact False.elim h
  | cons a rest ih =>
    unfold listFlatMap at h
    cases inList_append_iff.mp h with
    | inl h1 => exact ⟨a, Or.inl rfl, h1⟩
    | inr h2 =>
      rcases ih h2 with ⟨x, hx, hy⟩
      exact ⟨x, Or.inr hx, hy⟩

private theorem inList_filter_elim {α : Type} {p : α → Bool} {x : α} {xs : List α}
    (h : InList x (listFilter p xs)) : InList x xs ∧ p x = true := by
  induction xs with
  | nil => exact False.elim h
  | cons y rest ih =>
    unfold listFilter at h
    match hp : p y with
    | true =>
      rw [hp] at h
      cases h with
      | inl hxy =>
        subst hxy
        exact ⟨Or.inl rfl, hp⟩
      | inr hr =>
        rcases ih hr with ⟨hIn, hPx⟩
        exact ⟨Or.inr hIn, hPx⟩
    | false =>
      rw [hp] at h
      rcases ih h with ⟨hIn, hPx⟩
      exact ⟨Or.inr hIn, hPx⟩

private theorem listAll_elim {α : Type} {p : α → Bool} {xs : List α}
    (h : listAll p xs = true) : ∀ x, InList x xs → p x = true := by
  induction xs with
  | nil =>
    intro _ hIn
    exact False.elim hIn
  | cons y rest ih =>
    unfold listAll at h
    rcases bool_and_true h with ⟨hpy, hrest⟩
    intro x hIn
    cases hIn with
    | inl hxy =>
      subst hxy
      exact hpy
    | inr hr => exact ih hrest x hr

private theorem listAll_intro {α : Type} {p : α → Bool} {xs : List α}
    (h : ∀ x, InList x xs → p x = true) : listAll p xs = true := by
  induction xs with
  | nil => rfl
  | cons y rest ih =>
    unfold listAll
    exact bool_and_intro (h y (Or.inl rfl)) (ih (fun x hx => h x (Or.inr hx)))

private theorem listAny_elim {α : Type} {p : α → Bool} {xs : List α}
    (h : listAny p xs = true) : ∃ x, InList x xs ∧ p x = true := by
  induction xs with
  | nil => exact Bool.noConfusion h
  | cons y rest ih =>
    unfold listAny at h
    cases bool_or_true h with
    | inl hpy => exact ⟨y, Or.inl rfl, hpy⟩
    | inr hrest =>
      rcases ih hrest with ⟨x, hx, hpx⟩
      exact ⟨x, Or.inr hx, hpx⟩

private theorem listAny_intro {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (hx : InList x xs) (hp : p x = true) : listAny p xs = true := by
  induction xs with
  | nil => exact False.elim hx
  | cons y rest ih =>
    unfold listAny
    cases hx with
    | inl hxy =>
      subst hxy
      rw [hp]
      rfl
    | inr hr =>
      rw [ih hr]
      cases p y <;> rfl

private theorem listAny_false_elim {α : Type} {p : α → Bool} {xs : List α}
    (h : listAny p xs = false) : ∀ x, InList x xs → p x = false := by
  induction xs with
  | nil =>
    intro _ hIn
    exact False.elim hIn
  | cons y rest ih =>
    unfold listAny at h
    intro x hIn
    match hpy : p y with
    | true =>
      rw [hpy] at h
      exact Bool.noConfusion h
    | false =>
      rw [hpy] at h
      cases hIn with
      | inl hxy =>
        subst hxy
        exact hpy
      | inr hr => exact ih h x hr

private theorem listMap_length {α β : Type} (f : α → β) (xs : List α) :
    (listMap f xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ rest ih => exact congrArg (· + 1) ih

private theorem mem_allFin {N : Nat} (i : Fin N) : InList i (allFin N) := by
  induction N with
  | zero => exact Fin.elim0 i
  | succ N ih =>
    unfold allFin
    match i with
    | ⟨0, h0⟩ =>
      left
      exact Fin.ext rfl
    | ⟨k + 1, hk⟩ =>
      right
      let j : Fin N := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      have hj : InList j (allFin N) := ih j
      have hmap := inList_map_of (fun u : Fin N => (⟨u.1 + 1, Nat.succ_lt_succ u.2⟩ : Fin (N + 1))) hj
      exact hmap

private theorem allFin_length (N : Nat) : (allFin N).length = N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    unfold allFin
    change (listMap _ (allFin N)).length + 1 = N + 1
    rw [listMap_length, ih]

private theorem uniqueList_map_inj {α β : Type} (f : α → β)
    (hinj : ∀ a b, f a = f b → a = b) (xs : List α) (hU : UniqueList xs) :
    UniqueList (listMap f xs) := by
  induction xs with
  | nil => trivial
  | cons a rest ih =>
    rcases hU with ⟨hHead, hTail⟩
    refine ⟨?_, ih hTail⟩
    intro y hy heq
    rcases inList_map_elim hy with ⟨b, hb, hfb⟩
    exact hHead b hb (hinj a b (Eq.trans heq hfb.symm))

private theorem allFin_unique (N : Nat) : UniqueList (allFin N) := by
  induction N with
  | zero => trivial
  | succ N ih =>
    unfold allFin
    refine ⟨?_, ?_⟩
    · intro y hy heq
      rcases inList_map_elim hy with ⟨u, _, hu⟩
      have hval : (0 : Nat) = u.1 + 1 := Eq.trans (congrArg Fin.val heq) (congrArg Fin.val hu).symm
      exact Nat.noConfusion hval
    · refine uniqueList_map_inj (fun i : Fin N => (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (N + 1))) ?_ (allFin N) ih
      intro a b hab
      exact Fin.ext (Nat.succ.inj (congrArg Fin.val hab))

private theorem mem_allBits {n : Nat} (x : Bits n) : InList x (allBits n) := by
  induction n with
  | zero =>
    left
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    unfold allBits
    let tailX : Bits n := fun j => x ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
    have hTail : InList tailX (allBits n) := ih tailX
    have hExt : extendBit (x ⟨0, Nat.zero_lt_succ n⟩) tailX = x := by
      funext i
      match i with
      | ⟨0, h0⟩ =>
        have hi0 : (⟨0, h0⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext rfl
        rw [hi0]
        rfl
      | ⟨k + 1, hk⟩ => rfl
    match hb : x ⟨0, Nat.zero_lt_succ n⟩ with
    | false =>
      rw [hb] at hExt
      have hm := inList_map_of (extendBit false) hTail
      rw [hExt] at hm
      exact inList_append_iff.mpr (Or.inl hm)
    | true =>
      rw [hb] at hExt
      have hm := inList_map_of (extendBit true) hTail
      rw [hExt] at hm
      exact inList_append_iff.mpr (Or.inr hm)

private theorem mem_allFinMaps {n M : Nat} (g : Fin n → Fin M) : InList g (allFinMaps n M) := by
  induction n with
  | zero =>
    left
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    unfold allFinMaps
    let v0 : Fin M := g ⟨0, Nat.zero_lt_succ n⟩
    let tailG : Fin n → Fin M := fun j => g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
    have hv0 : InList v0 (allFin M) := mem_allFin v0
    have hTail : InList tailG (allFinMaps n M) := ih tailG
    have hExt : extendFinMap v0 tailG = g := by
      funext i
      match i with
      | ⟨0, h0⟩ =>
        have hi0 : (⟨0, h0⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext rfl
        rw [hi0]
        rfl
      | ⟨k + 1, hk⟩ => rfl
    have hm := inList_map_of (extendFinMap v0) hTail
    rw [hExt] at hm
    exact inList_flatMap_of (fun v => listMap (extendFinMap v) (allFinMaps n M)) hv0 hm

-- ----------------------------------------------------------------------------
-- Pillar A Proofs: `bs_le_depth`, `protocol_rank_bound`, `fooling_set_le_rectRank`,
-- `gadget_lift`, `neq2_or_concrete_gadget_lift`, `k31_constant_zero_bit_gadget_lift_rejected`
-- ----------------------------------------------------------------------------

private def queriedPath {n : Nat} : DTree n → Bits n → List (Fin n)
  | .leaf _, _ => []
  | .branch i lo hi, x =>
    match x i with
    | false => i :: queriedPath lo x
    | true => i :: queriedPath hi x

private theorem queriedPath_length_le {n : Nat} (t : DTree n) (x : Bits n) :
    (queriedPath t x).length ≤ depth t := by
  induction t with
  | leaf _ => exact Nat.le_refl 0
  | branch i lo hi ihLo ihHi =>
    dsimp only [queriedPath, depth]
    cases x i with
    | false =>
      dsimp
      have h1 : (queriedPath lo x).length ≤ natMax (depth lo) (depth hi) :=
        Nat.le_trans ihLo (natMax_ge_left (depth lo) (depth hi))
      omega
    | true =>
      dsimp
      have h1 : (queriedPath hi x).length ≤ natMax (depth lo) (depth hi) :=
        Nat.le_trans ihHi (natMax_ge_right (depth lo) (depth hi))
      omega

private theorem evalDTree_eq_of_path_agree {n : Nat} (t : DTree n) (x y : Bits n)
    (hAgree : ∀ i, InList i (queriedPath t x) → y i = x i) :
    evalDTree t y = evalDTree t x := by
  induction t with
  | leaf _ => rfl
  | branch i lo hi ihLo ihHi =>
    dsimp only [queriedPath] at hAgree
    dsimp only [evalDTree]
    cases hxi : x i with
    | false =>
      rw [hxi] at hAgree
      dsimp at hAgree
      have hyi : y i = false := Eq.trans (hAgree i (Or.inl rfl)) hxi
      rw [hyi]
      exact ihLo (fun j hj => hAgree j (Or.inr hj))
    | true =>
      rw [hxi] at hAgree
      dsimp at hAgree
      have hyi : y i = true := Eq.trans (hAgree i (Or.inl rfl)) hxi
      rw [hyi]
      exact ihHi (fun j hj => hAgree j (Or.inr hj))

private theorem sensitive_hits_path {n : Nat} (f : BoolFn n) (t : DTree n)
    (hComp : Computes t f) (x : Bits n) (B : Fin n → Bool)
    (hSens : f (flipBlock x B) ≠ f x) :
    ∃ i, InList i (queriedPath t x) ∧ B i = true := by
  match hAny : listAny B (queriedPath t x) with
  | true => exact listAny_elim hAny
  | false =>
    have hNoHit := listAny_false_elim hAny
    have hAgree : ∀ i, InList i (queriedPath t x) → flipBlock x B i = x i := by
      intro i hi
      unfold flipBlock
      rw [hNoHit i hi]
    have hEvalEq := evalDTree_eq_of_path_agree t x (flipBlock x B) hAgree
    rw [hComp (flipBlock x B), hComp x] at hEvalEq
    exact False.elim (hSens hEvalEq)

private theorem filter_length_partition {α : Type} (p : α → Bool) (xs : List α) :
    xs.length = (listFilter p xs).length + (listFilter (fun a => !(p a)) xs).length := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    unfold listFilter
    match hp : p a with
    | true =>
      change rest.length + 1 = ((listFilter p rest).length + 1) + (listFilter (fun x => !(p x)) rest).length
      omega
    | false =>
      change rest.length + 1 = (listFilter p rest).length + ((listFilter (fun x => !(p x)) rest).length + 1)
      omega

private theorem filter_preserves_pairwiseDisjoint {n : Nat} (p : (Fin n → Bool) → Bool)
    (Bs : List (Fin n → Bool)) (hDisj : PairwiseDisjoint Bs) :
    PairwiseDisjoint (listFilter p Bs) := by
  induction Bs with
  | nil => trivial
  | cons B rest ih =>
    rcases hDisj with ⟨hHead, hTail⟩
    unfold listFilter
    match p B with
    | false => exact ih hTail
    | true =>
      refine ⟨?_, ih hTail⟩
      intro B' hB'
      exact hHead B' (inList_filter_elim hB').1

private theorem filter_hit_empty_of_all_false {n : Nat} (i : Fin n)
    (Bs : List (Fin n → Bool)) (hAllFalse : ∀ B, InList B Bs → B i = false) :
    listFilter (fun B => B i) Bs = [] := by
  induction Bs with
  | nil => rfl
  | cons B rest ih =>
    unfold listFilter
    rw [hAllFalse B (Or.inl rfl)]
    exact ih (fun B' hB' => hAllFalse B' (Or.inr hB'))

private theorem pairwiseDisjoint_hits_le_one {n : Nat} (i : Fin n)
    (Bs : List (Fin n → Bool)) (hDisj : PairwiseDisjoint Bs) :
    (listFilter (fun B => B i) Bs).length ≤ 1 := by
  induction Bs with
  | nil => exact Nat.zero_le 1
  | cons B rest ih =>
    rcases hDisj with ⟨hHead, hTail⟩
    unfold listFilter
    match hBi : B i with
    | false => exact ih hTail
    | true =>
      have hRestFalse : ∀ B', InList B' rest → B' i = false := by
        intro B' hB'
        cases hHead B' hB' i with
        | inl h0 => exact False.elim (Bool.noConfusion (Eq.trans h0.symm hBi))
        | inr h1 => exact h1
      rw [filter_hit_empty_of_all_false i rest hRestFalse]
      exact Nat.le_refl 1

private theorem disjoint_hitting_le_length {n : Nat} (P : List (Fin n)) :
    ∀ (Bs : List (Fin n → Bool)),
      PairwiseDisjoint Bs →
      (∀ B, InList B Bs → ∃ i, InList i P ∧ B i = true) →
      Bs.length ≤ P.length := by
  induction P with
  | nil =>
    intro Bs _ hHit
    match Bs with
    | [] => exact Nat.le_refl 0
    | B :: _ =>
      rcases hHit B (Or.inl rfl) with ⟨_, hInNil, _⟩
      exact False.elim hInNil
  | cons i restP ih =>
    intro Bs hDisj hHit
    let hitBs := listFilter (fun B => B i) Bs
    let missBs := listFilter (fun B => !(B i)) Bs
    have hPart : Bs.length = hitBs.length + missBs.length :=
      filter_length_partition (fun B => B i) Bs
    have hHitLe : hitBs.length ≤ 1 := pairwiseDisjoint_hits_le_one i Bs hDisj
    have hMissDisj : PairwiseDisjoint missBs :=
      filter_preserves_pairwiseDisjoint (fun B => !(B i)) Bs hDisj
    have hMissHit : ∀ B, InList B missBs → ∃ j, InList j restP ∧ B j = true := by
      intro B hBMiss
      rcases inList_filter_elim hBMiss with ⟨hBIn, hNotBi⟩
      have hBiFalse : B i = false := by
        cases h : B i with
        | false => rfl
        | true =>
          rw [h] at hNotBi
          exact Bool.noConfusion hNotBi
      rcases hHit B hBIn with ⟨j, hjIn, hBj⟩
      cases hjIn with
      | inl hji =>
        subst hji
        exact False.elim (Bool.noConfusion (Eq.trans hBiFalse.symm hBj))
      | inr hjRest => exact ⟨j, hjRest, hBj⟩
    have hMissLe : missBs.length ≤ restP.length := ih missBs hMissDisj hMissHit
    change Bs.length ≤ restP.length + 1
    omega

private theorem sensitiveBlocks_le_depth {n : Nat} (f : BoolFn n) (t : DTree n)
    (hComp : Computes t f) (x : Bits n) (Bs : List (Fin n → Bool))
    (hSens : SensitiveBlocksAt f x Bs) :
    Bs.length ≤ depth t := by
  rcases hSens with ⟨hDisj, hFlip⟩
  have hHit : ∀ B, InList B Bs → ∃ i, InList i (queriedPath t x) ∧ B i = true :=
    fun B hB => sensitive_hits_path f t hComp x B (hFlip B hB)
  exact Nat.le_trans (disjoint_hitting_le_length (queriedPath t x) Bs hDisj hHit)
    (queriedPath_length_le t x)

private theorem blocksOfColoring_disjoint_aux {n : Nat} (col : Fin n → Fin (n + 1))
    (bs : List (Fin n)) (hU : UniqueList bs) :
    PairwiseDisjoint (listMap (fun b : Fin n => fun i : Fin n => Nat.beq (col i).1 b.1) bs) := by
  induction bs with
  | nil => trivial
  | cons b rest ih =>
    rcases hU with ⟨hHead, hTail⟩
    refine ⟨?_, ih hTail⟩
    intro B' hB' i
    rcases inList_map_elim hB' with ⟨b', hb', rfl⟩
    have hne : b ≠ b' := hHead b' hb'
    dsimp
    match h1 : Nat.beq (col i).1 b.1 with
    | false => exact Or.inl rfl
    | true =>
      right
      have hcol : (col i).1 = b.1 := nat_beq_true h1
      rw [hcol]
      apply nat_beq_of_ne
      intro hval
      exact hne (Fin.ext hval)

private theorem sensitiveFromColoring_valid {n : Nat} (f : BoolFn n) (x : Bits n)
    (col : Fin n → Fin (n + 1)) :
    SensitiveBlocksAt f x (sensitiveFromColoring f x col) := by
  unfold sensitiveFromColoring blocksOfColoring
  have hDisj0 := blocksOfColoring_disjoint_aux col (allFin n) (allFin_unique n)
  refine ⟨filter_preserves_pairwiseDisjoint _ _ hDisj0, ?_⟩
  intro B hB
  rcases inList_filter_elim hB with ⟨_, hNotEq⟩
  apply bool_beq_false
  cases h : Bool.beq (f (flipBlock x B)) (f x) with
  | false => rfl
  | true =>
    rw [h] at hNotEq
    exact Bool.noConfusion hNotEq

theorem bs_le_depth {n : Nat} (f : BoolFn n) (t : DTree n) (h : Computes t f) :
    blockSensitivity f ≤ depth t := by
  unfold blockSensitivity
  apply listMax_le
  intro len hLen
  rcases inList_flatMap_elim hLen with ⟨x, _, hMap⟩
  rcases inList_map_elim hMap with ⟨col, _, rfl⟩
  exact sensitiveBlocks_le_depth f t h x (sensitiveFromColoring f x col)
    (sensitiveFromColoring_valid f x col)

-- `firstTrueAux`, `rectRank`, and `protocol_rank_bound`

private theorem firstTrueAux_le_bound (pred : Nat → Bool) :
    ∀ (fuel curr : Nat), firstTrueAux pred fuel curr ≤ curr + fuel
  | 0, curr => by
    dsimp only [firstTrueAux]
    omega
  | fuel + 1, curr => by
    dsimp only [firstTrueAux]
    cases pred curr with
    | true =>
      dsimp
      omega
    | false =>
      dsimp
      have ih := firstTrueAux_le_bound pred fuel (curr + 1)
      omega

private theorem firstTrueAux_le_of_true (pred : Nat → Bool) :
    ∀ (fuel curr k : Nat),
      curr ≤ k → k ≤ curr + fuel → pred k = true → firstTrueAux pred fuel curr ≤ k
  | 0, curr, k, hck, hk, _ => by
    dsimp only [firstTrueAux]
    omega
  | fuel + 1, curr, k, hck, hk, hpk => by
    dsimp only [firstTrueAux]
    cases hpc : pred curr with
    | true =>
      dsimp
      exact hck
    | false =>
      dsimp
      have hne : curr ≠ k := by
        intro heq
        subst heq
        exact Bool.noConfusion (Eq.trans hpc.symm hpk)
      have hck1 : curr + 1 ≤ k := nat_succ_le_of_le_of_ne hck hne
      clear hne
      have hk1 : k ≤ (curr + 1) + fuel := by omega
      exact firstTrueAux_le_of_true pred fuel (curr + 1) k hck1 hk1 hpk

private theorem firstTrueAux_spec (pred : Nat → Bool) :
    ∀ (fuel curr : Nat), pred (curr + fuel) = true → pred (firstTrueAux pred fuel curr) = true
  | 0, curr, hp => by
    dsimp only [firstTrueAux]
    exact hp
  | fuel + 1, curr, hp => by
    dsimp only [firstTrueAux]
    cases hpc : pred curr with
    | true =>
      dsimp
      exact hpc
    | false =>
      dsimp
      have hEq : (curr + 1) + fuel = curr + (fuel + 1) := by omega
      rw [← hEq] at hp
      exact firstTrueAux_spec pred fuel (curr + 1) hp

private theorem mem_allMonoRects {X Y : Nat} (R : MonoRect X Y) :
    InList R (allMonoRects X Y) := by
  unfold allMonoRects
  apply inList_flatMap_of _ (mem_allBits R.inA)
  apply inList_flatMap_of _ (mem_allBits R.inB)
  cases hc : R.color with
  | false =>
    left
    cases R
    dsimp at hc
    subst hc
    rfl
  | true =>
    right
    left
    cases R
    dsimp at hc
    subst hc
    rfl

private theorem mem_allListsOfLen {α : Type} (pool : List α)
    (hAll : ∀ a : α, InList a pool) :
    ∀ (xs : List α), InList xs (allListsOfLen pool xs.length)
  | [] => Or.inl rfl
  | a :: rest => by
    change InList (a :: rest) (allListsOfLen pool (rest.length + 1))
    unfold allListsOfLen
    apply inList_flatMap_of _ (hAll a)
    exact inList_map_of (fun rs => a :: rs) (mem_allListsOfLen pool hAll rest)

private theorem coversAndMonoBool_iff {X Y : Nat} (M : Fin X → Fin Y → Bool)
    (Rs : List (MonoRect X Y)) :
    coversAndMonoBool M Rs = true ↔ CoversAndMono M Rs := by
  unfold coversAndMonoBool CoversAndMono
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases bool_and_true h with ⟨hCov, hMono⟩
    refine ⟨?_, ?_⟩
    · intro x y
      have hx := listAll_elim hCov x (mem_allFin x)
      have hy := listAll_elim hx y (mem_allFin y)
      exact listAny_elim hy
    · intro R hR x y hIn
      have h1 := listAll_elim hMono R hR
      have h2 := listAll_elim h1 x (mem_allFin x)
      have h3 := listAll_elim h2 y (mem_allFin y)
      rw [hIn] at h3
      exact bool_beq_true h3
  · rcases h with ⟨hCov, hMono⟩
    apply bool_and_intro
    · apply listAll_intro
      intro x _
      apply listAll_intro
      intro y _
      rcases hCov x y with ⟨R, hR, hIn⟩
      exact listAny_intro hR hIn
    · apply listAll_intro
      intro R hR
      apply listAll_intro
      intro x _
      apply listAll_intro
      intro y _
      match hIn : inRect R x y with
      | false => rfl
      | true => exact bool_beq_of_eq (hMono R hR x y hIn)

private theorem anyUpTo_intro (pred : Nat → Bool) {m k : Nat}
    (hmk : m ≤ k) (hm : pred m = true) : anyUpTo pred k = true := by
  induction k with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    exact hm
  | succ k ih =>
    unfold anyUpTo
    match hle : Nat.ble m k with
    | true =>
      rw [ih (nat_ble_true hle)]
      rfl
    | false =>
      have hgt : k < m := nat_ble_false hle
      have hmeq : m = k + 1 := by omega
      rw [← hmeq, hm]
      cases anyUpTo pred k <;> rfl

private theorem anyUpTo_elim (pred : Nat → Bool) :
    ∀ {k : Nat}, anyUpTo pred k = true → ∃ m, m ≤ k ∧ pred m = true
  | 0, h => ⟨0, Nat.le_refl 0, h⟩
  | k + 1, h => by
    unfold anyUpTo at h
    cases bool_or_true h with
    | inl h1 =>
      rcases anyUpTo_elim pred h1 with ⟨m, hmk, hm⟩
      exact ⟨m, Nat.le_trans hmk (Nat.le_succ k), hm⟩
    | inr h2 => exact ⟨k + 1, Nat.le_refl (k + 1), h2⟩

private theorem allListsOfLen_length {α : Type} (pool : List α) :
    ∀ {m : Nat} {xs : List α}, InList xs (allListsOfLen pool m) → xs.length = m
  | 0, xs, h => by
    cases h with
    | inl h0 =>
      subst h0
      rfl
    | inr h1 => exact False.elim h1
  | m + 1, xs, h => by
    unfold allListsOfLen at h
    rcases inList_flatMap_elim h with ⟨r, _, hMap⟩
    rcases inList_map_elim hMap with ⟨rs, hrs, rfl⟩
    exact congrArg (· + 1) (allListsOfLen_length pool hrs)

private theorem hasRectCoverAtMostBool_of_cover {X Y : Nat} (M : Fin X → Fin Y → Bool)
    (Rs : List (MonoRect X Y)) (k : Nat) (hCov : CoversAndMono M Rs) (hLen : Rs.length ≤ k) :
    hasRectCoverAtMostBool M k = true := by
  unfold hasRectCoverAtMostBool
  apply anyUpTo_intro _ hLen
  have hInLists := mem_allListsOfLen (allMonoRects X Y) mem_allMonoRects Rs
  exact listAny_intro hInLists ((coversAndMonoBool_iff M Rs).mpr hCov)

private theorem rectRank_le_of_cover {X Y : Nat} (M : Fin X → Fin Y → Bool)
    (Rs : List (MonoRect X Y)) (hCov : CoversAndMono M Rs) :
    rectRank M ≤ Rs.length := by
  unfold rectRank
  match hle : Nat.ble Rs.length (X * Y) with
  | true =>
    have hk : Rs.length ≤ 0 + X * Y := by
      have h1 := nat_ble_true hle
      omega
    exact firstTrueAux_le_of_true (hasRectCoverAtMostBool M) (X * Y) 0 Rs.length
      (Nat.zero_le _) hk (hasRectCoverAtMostBool_of_cover M Rs Rs.length hCov (Nat.le_refl _))
  | false =>
    have hgt : X * Y < Rs.length := nat_ble_false hle
    have hBound := firstTrueAux_le_bound (hasRectCoverAtMostBool M) (X * Y) 0
    omega

private def singletonCover {X Y : Nat} (M : Fin X → Fin Y → Bool) : List (MonoRect X Y) :=
  listFlatMap (fun x : Fin X =>
    listMap (fun y : Fin Y =>
      ({ inA := fun x' => Nat.beq x'.1 x.1
       , inB := fun y' => Nat.beq y'.1 y.1
       , color := M x y } : MonoRect X Y)) (allFin Y)) (allFin X)

private theorem listFlatMap_const_len {α β : Type} (f : α → List β) (c : Nat)
    (xs : List α) (hc : ∀ a, InList a xs → (f a).length = c) :
    (listFlatMap f xs).length = xs.length * c := by
  induction xs with
  | nil =>
    change 0 = 0 * c
    omega
  | cons a rest ih =>
    unfold listFlatMap
    rw [List.length_append, hc a (Or.inl rfl), ih (fun b hb => hc b (Or.inr hb))]
    change c + rest.length * c = (rest.length + 1) * c
    rw [Nat.succ_mul, Nat.add_comm]

private theorem singletonCover_valid {X Y : Nat} (M : Fin X → Fin Y → Bool) :
    CoversAndMono M (singletonCover M) ∧ (singletonCover M).length = X * Y := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x y
    let Rxy : MonoRect X Y :=
      { inA := fun x' => Nat.beq x'.1 x.1
      , inB := fun y' => Nat.beq y'.1 y.1
      , color := M x y }
    refine ⟨Rxy, ?_, ?_⟩
    · unfold singletonCover
      apply inList_flatMap_of _ (mem_allFin x)
      exact inList_map_of (fun y0 : Fin Y =>
        ({ inA := fun x' => Nat.beq x'.1 x.1
         , inB := fun y' => Nat.beq y'.1 y0.1
         , color := M x y0 } : MonoRect X Y)) (mem_allFin y)
    · unfold inRect
      exact bool_and_intro (Nat.beq_refl x.1) (Nat.beq_refl y.1)
  · intro R hR x y hIn
    unfold singletonCover at hR
    rcases inList_flatMap_elim hR with ⟨x0, _, hMap⟩
    rcases inList_map_elim hMap with ⟨y0, _, rfl⟩
    unfold inRect at hIn
    rcases bool_and_true hIn with ⟨hx, hy⟩
    have hxeq : x = x0 := Fin.ext (nat_beq_true hx)
    have hyeq : y = y0 := Fin.ext (nat_beq_true hy)
    rw [hxeq, hyeq]
  · unfold singletonCover
    rw [listFlatMap_const_len _ Y (allFin X)]
    · rw [allFin_length X]
    · intro x _
      rw [listMap_length, allFin_length Y]

private theorem exists_cover_of_rectRank {X Y : Nat} (M : Fin X → Fin Y → Bool) :
    ∃ Rs : List (MonoRect X Y), CoversAndMono M Rs ∧ Rs.length ≤ rectRank M := by
  rcases singletonCover_valid M with ⟨hCov0, hLen0⟩
  have hTop : hasRectCoverAtMostBool M (0 + X * Y) = true := by
    have h1 : (singletonCover M).length ≤ 0 + X * Y := by omega
    exact hasRectCoverAtMostBool_of_cover M (singletonCover M) (0 + X * Y) hCov0 h1
  have hAtRank : hasRectCoverAtMostBool M (rectRank M) = true :=
    firstTrueAux_spec (hasRectCoverAtMostBool M) (X * Y) 0 hTop
  rcases anyUpTo_elim _ hAtRank with ⟨m, hmLe, hAny⟩
  rcases listAny_elim hAny with ⟨Rs, hRsIn, hRsBool⟩
  have hLenEq : Rs.length = m := allListsOfLen_length (allMonoRects X Y) hRsIn
  exact ⟨Rs, (coversAndMonoBool_iff M Rs).mp hRsBool, by omega⟩

private def protocolRectsAux {X Y : Nat} :
    Protocol (Fin X) (Fin Y) → (Fin X → Bool) → (Fin Y → Bool) → List (MonoRect X Y)
  | .leaf c, curA, curB => [{ inA := curA, inB := curB, color := c }]
  | .alice s lo hi, curA, curB =>
    protocolRectsAux lo (fun x => curA x && !(s x)) curB ++
    protocolRectsAux hi (fun x => curA x && s x) curB
  | .bob s lo hi, curA, curB =>
    protocolRectsAux lo curA (fun y => curB y && !(s y)) ++
    protocolRectsAux hi curA (fun y => curB y && s y)

private theorem pow2_pos (k : Nat) : 1 ≤ 2 ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

private theorem pow2_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    exact Nat.le_refl 1
  | succ b ih =>
    match hle : Nat.ble a b with
    | true =>
      have h1 := ih (nat_ble_true hle)
      rw [Nat.pow_succ]
      omega
    | false =>
      have hgt := nat_ble_false hle
      have hab : a = b + 1 := by omega
      subst hab
      exact Nat.le_refl _

private theorem protocolRectsAux_len_le {X Y : Nat} (P : Protocol (Fin X) (Fin Y)) :
    ∀ (curA : Fin X → Bool) (curB : Fin Y → Bool),
      (protocolRectsAux P curA curB).length ≤ 2 ^ cost P := by
  induction P with
  | leaf _ =>
    intro _ _
    exact Nat.le_refl 1
  | alice s lo hi ihLo ihHi =>
    intro curA curB
    unfold protocolRectsAux cost
    rw [List.length_append]
    have hLo : (protocolRectsAux lo (fun x => curA x && !(s x)) curB).length ≤
        2 ^ natMax (cost lo) (cost hi) :=
      Nat.le_trans (ihLo _ _) (pow2_mono (natMax_ge_left _ _))
    have hHi : (protocolRectsAux hi (fun x => curA x && s x) curB).length ≤
        2 ^ natMax (cost lo) (cost hi) :=
      Nat.le_trans (ihHi _ _) (pow2_mono (natMax_ge_right _ _))
    have hPow : 2 ^ (1 + natMax (cost lo) (cost hi)) =
        2 ^ natMax (cost lo) (cost hi) + 2 ^ natMax (cost lo) (cost hi) := by
      rw [Nat.add_comm 1 _, Nat.pow_succ]
      omega
    omega
  | bob s lo hi ihLo ihHi =>
    intro curA curB
    unfold protocolRectsAux cost
    rw [List.length_append]
    have hLo : (protocolRectsAux lo curA (fun y => curB y && !(s y))).length ≤
        2 ^ natMax (cost lo) (cost hi) :=
      Nat.le_trans (ihLo _ _) (pow2_mono (natMax_ge_left _ _))
    have hHi : (protocolRectsAux hi curA (fun y => curB y && s y)).length ≤
        2 ^ natMax (cost lo) (cost hi) :=
      Nat.le_trans (ihHi _ _) (pow2_mono (natMax_ge_right _ _))
    have hPow : 2 ^ (1 + natMax (cost lo) (cost hi)) =
        2 ^ natMax (cost lo) (cost hi) + 2 ^ natMax (cost lo) (cost hi) := by
      rw [Nat.add_comm 1 _, Nat.pow_succ]
      omega
    omega

private theorem protocolRectsAux_subrect {X Y : Nat} (P : Protocol (Fin X) (Fin Y)) :
    ∀ (curA : Fin X → Bool) (curB : Fin Y → Bool) (R : MonoRect X Y) (x : Fin X) (y : Fin Y),
      InList R (protocolRectsAux P curA curB) → inRect R x y = true →
        curA x = true ∧ curB y = true := by
  induction P with
  | leaf _ =>
    intro curA curB R x y hR hIn
    cases hR with
    | inl hEq =>
      subst hEq
      exact bool_and_true hIn
    | inr hNil => exact False.elim hNil
  | alice s lo hi ihLo ihHi =>
    intro curA curB R x y hR hIn
    unfold protocolRectsAux at hR
    cases inList_append_iff.mp hR with
    | inl hLo =>
      rcases ihLo _ _ R x y hLo hIn with ⟨hA, hB⟩
      exact ⟨(bool_and_true hA).1, hB⟩
    | inr hHi =>
      rcases ihHi _ _ R x y hHi hIn with ⟨hA, hB⟩
      exact ⟨(bool_and_true hA).1, hB⟩
  | bob s lo hi ihLo ihHi =>
    intro curA curB R x y hR hIn
    unfold protocolRectsAux at hR
    cases inList_append_iff.mp hR with
    | inl hLo =>
      rcases ihLo _ _ R x y hLo hIn with ⟨hA, hB⟩
      exact ⟨hA, (bool_and_true hB).1⟩
    | inr hHi =>
      rcases ihHi _ _ R x y hHi hIn with ⟨hA, hB⟩
      exact ⟨hA, (bool_and_true hB).1⟩

private theorem protocolRectsAux_spec {X Y : Nat} (P : Protocol (Fin X) (Fin Y)) :
    ∀ (curA : Fin X → Bool) (curB : Fin Y → Bool),
      (∀ (x : Fin X) (y : Fin Y), curA x = true → curB y = true →
        ∃ R, InList R (protocolRectsAux P curA curB) ∧ inRect R x y = true) ∧
      (∀ R, InList R (protocolRectsAux P curA curB) →
        ∀ (x : Fin X) (y : Fin Y), inRect R x y = true → evalProtocol P x y = R.color) := by
  induction P with
  | leaf c =>
    intro curA curB
    refine ⟨?_, ?_⟩
    · intro x y hx hy
      exact ⟨{ inA := curA, inB := curB, color := c }, Or.inl rfl, bool_and_intro hx hy⟩
    · intro R hR _ _ _
      cases hR with
      | inl hEq =>
        subst hEq
        rfl
      | inr hNil => exact False.elim hNil
  | alice s lo hi ihLo ihHi =>
    intro curA curB
    refine ⟨?_, ?_⟩
    · intro x y hx hy
      unfold protocolRectsAux
      match hs : s x with
      | false =>
        have hxLo : (curA x && !(s x)) = true := by
          rw [hx, hs]
          rfl
        rcases (ihLo (fun u => curA u && !(s u)) curB).1 x y hxLo hy with ⟨R, hR, hIn⟩
        exact ⟨R, inList_append_iff.mpr (Or.inl hR), hIn⟩
      | true =>
        have hxHi : (curA x && s x) = true := bool_and_intro hx hs
        rcases (ihHi (fun u => curA u && s u) curB).1 x y hxHi hy with ⟨R, hR, hIn⟩
        exact ⟨R, inList_append_iff.mpr (Or.inr hR), hIn⟩
    · intro R hR x y hIn
      unfold protocolRectsAux at hR
      unfold evalProtocol
      cases inList_append_iff.mp hR with
      | inl hLo =>
        rcases protocolRectsAux_subrect lo (fun u => curA u && !(s u)) curB R x y hLo hIn with ⟨hA, _⟩
        have hNotS : !(s x) = true := (bool_and_true hA).2
        have hsFalse : s x = false := by
          cases hs : s x with
          | false => rfl
          | true =>
            rw [hs] at hNotS
            exact Bool.noConfusion hNotS
        rw [hsFalse]
        exact (ihLo _ _).2 R hLo x y hIn
      | inr hHi =>
        rcases protocolRectsAux_subrect hi (fun u => curA u && s u) curB R x y hHi hIn with ⟨hA, _⟩
        have hsTrue : s x = true := (bool_and_true hA).2
        rw [hsTrue]
        exact (ihHi _ _).2 R hHi x y hIn
  | bob s lo hi ihLo ihHi =>
    intro curA curB
    refine ⟨?_, ?_⟩
    · intro x y hx hy
      unfold protocolRectsAux
      match hs : s y with
      | false =>
        have hyLo : (curB y && !(s y)) = true := by
          rw [hy, hs]
          rfl
        rcases (ihLo curA (fun v => curB v && !(s v))).1 x y hx hyLo with ⟨R, hR, hIn⟩
        exact ⟨R, inList_append_iff.mpr (Or.inl hR), hIn⟩
      | true =>
        have hyHi : (curB y && s y) = true := bool_and_intro hy hs
        rcases (ihHi curA (fun v => curB v && s v)).1 x y hx hyHi with ⟨R, hR, hIn⟩
        exact ⟨R, inList_append_iff.mpr (Or.inr hR), hIn⟩
    · intro R hR x y hIn
      unfold protocolRectsAux at hR
      unfold evalProtocol
      cases inList_append_iff.mp hR with
      | inl hLo =>
        rcases protocolRectsAux_subrect lo curA (fun v => curB v && !(s v)) R x y hLo hIn with ⟨_, hB⟩
        have hNotS : !(s y) = true := (bool_and_true hB).2
        have hsFalse : s y = false := by
          cases hs : s y with
          | false => rfl
          | true =>
            rw [hs] at hNotS
            exact Bool.noConfusion hNotS
        rw [hsFalse]
        exact (ihLo _ _).2 R hLo x y hIn
      | inr hHi =>
        rcases protocolRectsAux_subrect hi curA (fun v => curB v && s v) R x y hHi hIn with ⟨_, hB⟩
        have hsTrue : s y = true := (bool_and_true hB).2
        rw [hsTrue]
        exact (ihHi _ _).2 R hHi x y hIn

theorem protocol_rank_bound {X Y : Nat} (P : Protocol (Fin X) (Fin Y))
    (M : Fin X → Fin Y → Bool) (h : ComputesMatrix P M) :
    rectRank M ≤ 2 ^ cost P := by
  let Rs := protocolRectsAux P (fun _ => true) (fun _ => true)
  rcases protocolRectsAux_spec P (fun _ => true) (fun _ => true) with ⟨hCov, hMonoP⟩
  have hCoversM : CoversAndMono M Rs := by
    refine ⟨fun x y => hCov x y rfl rfl, ?_⟩
    intro R hR x y hIn
    rw [← h x y]
    exact hMonoP R hR x y hIn
  exact Nat.le_trans (rectRank_le_of_cover M Rs hCoversM)
    (protocolRectsAux_len_le P (fun _ => true) (fun _ => true))

-- Fooling-set lower bounds & `rectRank blockEqMatrix = 4`

private theorem filter_preserves_foolingSet {X Y : Nat}
    (M : Fin X → Fin Y → Bool) (c : Bool) (pred : Fin X × Fin Y → Bool)
    (S : List (Fin X × Fin Y)) (hFool : IsFoolingSet M c S) :
    IsFoolingSet M c (listFilter pred S) := by
  rcases hFool with ⟨hU, hColor, hCross⟩
  refine ⟨?_, ?_, ?_⟩
  · induction S with
    | nil => trivial
    | cons p rest ih =>
      rcases hU with ⟨hHead, hTail⟩
      unfold listFilter
      match pred p with
      | false => exact ih hTail (fun q hq => hColor q (Or.inr hq))
                  (fun q1 hq1 q2 hq2 => hCross q1 (Or.inr hq1) q2 (Or.inr hq2))
      | true =>
        refine ⟨?_, ih hTail (fun q hq => hColor q (Or.inr hq))
                  (fun q1 hq1 q2 hq2 => hCross q1 (Or.inr hq1) q2 (Or.inr hq2))⟩
        intro q hq
        exact hHead q (inList_filter_elim hq).1
  · intro p hp
    exact hColor p (inList_filter_elim hp).1
  · intro p hp q hq hne
    exact hCross p (inList_filter_elim hp).1 q (inList_filter_elim hq).1 hne

private theorem mono_rect_fooling_hits_le_one {X Y : Nat}
    (M : Fin X → Fin Y → Bool) (c : Bool) (R : MonoRect X Y)
    (hMonoR : ∀ x y, inRect R x y = true → M x y = R.color)
    (S : List (Fin X × Fin Y)) (hFool : IsFoolingSet M c S) :
    (listFilter (fun p => inRect R p.1 p.2) S).length ≤ 1 := by
  rcases hFool with ⟨hU, hColor, hCross⟩
  induction S with
  | nil => exact Nat.zero_le 1
  | cons p rest ih =>
    rcases hU with ⟨hHead, hTail⟩
    unfold listFilter
    match hInP : inRect R p.1 p.2 with
    | false =>
      exact ih hTail
        (fun q hq => hColor q (Or.inr hq))
        (fun q1 hq1 q2 hq2 => hCross q1 (Or.inr hq1) q2 (Or.inr hq2))
    | true =>
      have hRestEmpty : listFilter (fun q => inRect R q.1 q.2) rest = [] := by
        have hNoHit : ∀ q, InList q rest → inRect R q.1 q.2 = false := by
          intro q hq
          match hInQ : inRect R q.1 q.2 with
          | false => rfl
          | true =>
            have hne : p ≠ q := hHead q hq
            have hRC : R.color = c := Eq.trans (hMonoR p.1 p.2 hInP).symm (hColor p (Or.inl rfl))
            rcases bool_and_true hInP with ⟨hpA, hpB⟩
            rcases bool_and_true hInQ with ⟨hqA, hqB⟩
            have hCross1 : M p.1 q.2 = c :=
              Eq.trans (hMonoR p.1 q.2 (bool_and_intro hpA hqB)) hRC
            have hCross2 : M q.1 p.2 = c :=
              Eq.trans (hMonoR q.1 p.2 (bool_and_intro hqA hpB)) hRC
            cases hCross p (Or.inl rfl) q (Or.inr hq) hne with
            | inl h1 => exact False.elim (h1 hCross1)
            | inr h2 => exact False.elim (h2 hCross2)
        clear hHead hTail hColor hCross ih hInP
        induction rest with
        | nil => rfl
        | cons q qs ihEmpty =>
          unfold listFilter
          rw [hNoHit q (Or.inl rfl)]
          exact ihEmpty (fun q' hq' => hNoHit q' (Or.inr hq'))
      rw [hRestEmpty]
      exact Nat.le_refl 1

private theorem fooling_le_rects_of_covered {X Y : Nat}
    (M : Fin X → Fin Y → Bool) (c : Bool) (Rs : List (MonoRect X Y))
    (hMono : ∀ R, InList R Rs → ∀ x y, inRect R x y = true → M x y = R.color) :
    ∀ (S : List (Fin X × Fin Y)),
      IsFoolingSet M c S →
      (∀ p, InList p S → ∃ R, InList R Rs ∧ inRect R p.1 p.2 = true) →
      S.length ≤ Rs.length := by
  induction Rs with
  | nil =>
    intro S _ hCov
    match S with
    | [] => exact Nat.le_refl 0
    | p :: _ =>
      rcases hCov p (Or.inl rfl) with ⟨_, hNil, _⟩
      exact False.elim hNil
  | cons R restRs ih =>
    intro S hFool hCov
    let hitS := listFilter (fun p => inRect R p.1 p.2) S
    let missS := listFilter (fun p => !(inRect R p.1 p.2)) S
    have hPart : S.length = hitS.length + missS.length :=
      filter_length_partition (fun p => inRect R p.1 p.2) S
    have hHitLe : hitS.length ≤ 1 :=
      mono_rect_fooling_hits_le_one M c R (hMono R (Or.inl rfl)) S hFool
    have hMissFool : IsFoolingSet M c missS :=
      filter_preserves_foolingSet M c (fun p => !(inRect R p.1 p.2)) S hFool
    have hMissCov : ∀ p, InList p missS → ∃ R', InList R' restRs ∧ inRect R' p.1 p.2 = true := by
      intro p hpMiss
      rcases inList_filter_elim hpMiss with ⟨hpIn, hNotInR⟩
      have hFalse : inRect R p.1 p.2 = false := by
        cases h : inRect R p.1 p.2 with
        | false => rfl
        | true =>
          rw [h] at hNotInR
          exact Bool.noConfusion hNotInR
      rcases hCov p hpIn with ⟨R', hR'In, hInR'⟩
      cases hR'In with
      | inl hEq =>
        subst hEq
        exact False.elim (Bool.noConfusion (Eq.trans hFalse.symm hInR'))
      | inr hRest => exact ⟨R', hRest, hInR'⟩
    have hMissLe := ih (fun R' hR' => hMono R' (Or.inr hR')) missS hMissFool hMissCov
    change S.length ≤ restRs.length + 1
    omega

private theorem single_fooling_le_rectRank {X Y : Nat}
    (M : Fin X → Fin Y → Bool) (c : Bool) (S : List (Fin X × Fin Y))
    (hFool : IsFoolingSet M c S) :
    S.length ≤ rectRank M := by
  rcases exists_cover_of_rectRank M with ⟨Rs, ⟨hCov, hMono⟩, hLen⟩
  have hLe := fooling_le_rects_of_covered M c Rs hMono S hFool (fun p _ => hCov p.1 p.2)
  exact Nat.le_trans hLe hLen

private theorem two_color_fooling_le_rectRank {X Y : Nat}
    (M : Fin X → Fin Y → Bool) (S1 S0 : List (Fin X × Fin Y))
    (hFool1 : IsFoolingSet M true S1) (hFool0 : IsFoolingSet M false S0) :
    S1.length + S0.length ≤ rectRank M := by
  rcases exists_cover_of_rectRank M with ⟨Rs, ⟨hCov, hMono⟩, hLen⟩
  let Rs1 := listFilter (fun R => R.color) Rs
  let Rs0 := listFilter (fun R => !(R.color)) Rs
  have hPartRs : Rs.length = Rs1.length + Rs0.length :=
    filter_length_partition (fun R => R.color) Rs
  have hMono1 : ∀ R, InList R Rs1 → ∀ x y, inRect R x y = true → M x y = R.color :=
    fun R hR => hMono R (inList_filter_elim hR).1
  have hMono0 : ∀ R, InList R Rs0 → ∀ x y, inRect R x y = true → M x y = R.color :=
    fun R hR => hMono R (inList_filter_elim hR).1
  have hCov1 : ∀ p, InList p S1 → ∃ R, InList R Rs1 ∧ inRect R p.1 p.2 = true := by
    intro p hp
    rcases hCov p.1 p.2 with ⟨R, hR, hIn⟩
    have hCol : R.color = true := Eq.trans (hMono R hR p.1 p.2 hIn).symm (hFool1.2.1 p hp)
    have hIn1 : InList R Rs1 := by
      dsimp only [Rs1]
      clear hFool1 hFool0 hLen hPartRs hMono1 hMono0 hCov hMono hp hIn Rs1 Rs0
      induction Rs with
      | nil => exact False.elim hR
      | cons Q qs ih =>
        dsimp only [listFilter]
        cases hR with
        | inl hEq =>
          subst hEq
          rw [hCol]
          exact Or.inl rfl
        | inr hTail =>
          cases Q.color with
          | true => exact Or.inr (ih hTail)
          | false => exact ih hTail
    exact ⟨R, hIn1, hIn⟩
  have hCov0 : ∀ p, InList p S0 → ∃ R, InList R Rs0 ∧ inRect R p.1 p.2 = true := by
    intro p hp
    rcases hCov p.1 p.2 with ⟨R, hR, hIn⟩
    have hCol : R.color = false := Eq.trans (hMono R hR p.1 p.2 hIn).symm (hFool0.2.1 p hp)
    have hIn0 : InList R Rs0 := by
      dsimp only [Rs0]
      clear hFool1 hFool0 hLen hPartRs hMono1 hMono0 hCov hMono hCov1 hp hIn Rs1 Rs0
      induction Rs with
      | nil => exact False.elim hR
      | cons Q qs ih =>
        dsimp only [listFilter]
        cases hR with
        | inl hEq =>
          subst hEq
          rw [hCol]
          exact Or.inl rfl
        | inr hTail =>
          cases Q.color with
          | false => exact Or.inr (ih hTail)
          | true => exact ih hTail
    exact ⟨R, hIn0, hIn⟩
  have hLe1 := fooling_le_rects_of_covered M true Rs1 hMono1 S1 hFool1 hCov1
  have hLe0 := fooling_le_rects_of_covered M false Rs0 hMono0 S0 hFool0 hCov0
  omega

private def f4_0 : Fin 4 := ⟨0, Nat.zero_lt_succ 3⟩
private def f4_2 : Fin 4 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩

private def blockEqProto : Protocol (Fin 4) (Fin 4) :=
  .alice (fun x => Nat.ble 2 x.1)
    (.bob (fun y => Nat.ble 2 y.1) (.leaf true) (.leaf false))
    (.bob (fun y => Nat.ble 2 y.1) (.leaf false) (.leaf true))

theorem fooling_set_le_rectRank :
    (∀ {X Y : Nat} (M : Fin X → Fin Y → Bool) (c : Bool) (S : List (Fin X × Fin Y)),
      IsFoolingSet M c S → S.length ≤ rectRank M) ∧
    (∀ {X Y : Nat} (M : Fin X → Fin Y → Bool) (S1 S0 : List (Fin X × Fin Y)),
      IsFoolingSet M true S1 → IsFoolingSet M false S0 → S1.length + S0.length ≤ rectRank M) ∧
    rectRank blockEqMatrix = 4 := by
  refine ⟨fun M c S h => single_fooling_le_rectRank M c S h,
          fun M S1 S0 h1 h0 => two_color_fooling_le_rectRank M S1 S0 h1 h0, ?_⟩
  let S1 : List (Fin 4 × Fin 4) := [(f4_0, f4_0), (f4_2, f4_2)]
  let S0 : List (Fin 4 × Fin 4) := [(f4_0, f4_2), (f4_2, f4_0)]
  have hF1 : IsFoolingSet blockEqMatrix true S1 := by
    refine ⟨⟨?_, ⟨fun _ h => False.elim h, trivial⟩⟩, ?_, ?_⟩
    · intro y hy heq
      cases hy with
      | inl hyEq =>
        subst hyEq
        have h02 : (0 : Nat) = 2 := congrArg (fun p : Fin 4 × Fin 4 => p.1.1) heq
        exact Nat.noConfusion h02
      | inr hNil => exact False.elim hNil
    · intro p hp
      cases hp with
      | inl h1 => subst h1; rfl
      | inr h2 =>
        cases h2 with
        | inl h3 => subst h3; rfl
        | inr hNil => exact False.elim hNil
    · intro p hp q hq hne
      cases hp with
      | inl hp0 =>
        subst hp0
        cases hq with
        | inl hq0 => subst hq0; exact False.elim (hne rfl)
        | inr hq2 =>
          cases hq2 with
          | inl hq2Eq => subst hq2Eq; left; intro hc; exact Bool.noConfusion hc
          | inr hNil => exact False.elim hNil
      | inr hp2 =>
        cases hp2 with
        | inl hp2Eq =>
          subst hp2Eq
          cases hq with
          | inl hq0 => subst hq0; left; intro hc; exact Bool.noConfusion hc
          | inr hq2 =>
            cases hq2 with
            | inl hq2Eq => subst hq2Eq; exact False.elim (hne rfl)
            | inr hNil => exact False.elim hNil
        | inr hNil => exact False.elim hNil
  have hF0 : IsFoolingSet blockEqMatrix false S0 := by
    refine ⟨⟨?_, ⟨fun _ h => False.elim h, trivial⟩⟩, ?_, ?_⟩
    · intro y hy heq
      cases hy with
      | inl hyEq =>
        subst hyEq
        have h02 : (0 : Nat) = 2 := congrArg (fun p : Fin 4 × Fin 4 => p.1.1) heq
        exact Nat.noConfusion h02
      | inr hNil => exact False.elim hNil
    · intro p hp
      cases hp with
      | inl h1 => subst h1; rfl
      | inr h2 =>
        cases h2 with
        | inl h3 => subst h3; rfl
        | inr hNil => exact False.elim hNil
    · intro p hp q hq hne
      cases hp with
      | inl hp0 =>
        subst hp0
        cases hq with
        | inl hq0 => subst hq0; exact False.elim (hne rfl)
        | inr hq2 =>
          cases hq2 with
          | inl hq2Eq => subst hq2Eq; left; intro hc; exact Bool.noConfusion hc
          | inr hNil => exact False.elim hNil
      | inr hp2 =>
        cases hp2 with
        | inl hp2Eq =>
          subst hp2Eq
          cases hq with
          | inl hq0 => subst hq0; left; intro hc; exact Bool.noConfusion hc
          | inr hq2 =>
            cases hq2 with
            | inl hq2Eq => subst hq2Eq; exact False.elim (hne rfl)
            | inr hNil => exact False.elim hNil
        | inr hNil => exact False.elim hNil
  have hLower : 4 ≤ rectRank blockEqMatrix :=
    two_color_fooling_le_rectRank blockEqMatrix S1 S0 hF1 hF0
  have hComp : ComputesMatrix blockEqProto blockEqMatrix := by
    intro x y
    dsimp only [blockEqProto, blockEqMatrix, evalProtocol]
    cases Nat.ble 2 x.1 <;> cases Nat.ble 2 y.1 <;> rfl
  have hUpper : rectRank blockEqMatrix ≤ 4 := by
    have hP := protocol_rank_bound blockEqProto blockEqMatrix hComp
    have hCost : 2 ^ cost blockEqProto = 4 := rfl
    rw [hCost] at hP
    exact hP
  omega

-- `queryDepth`, `fin_card_le_of_injective`, and `gadget_lift`

private theorem mem_allDTreesAtMost {n : Nat} (d : Nat) :
    ∀ (t : DTree n), depth t ≤ d → InList t (allDTreesAtMost n d) := by
  induction d with
  | zero =>
    intro t hd
    cases t with
    | leaf b =>
      cases b with
      | false => exact Or.inl rfl
      | true => exact Or.inr (Or.inl rfl)
    | branch _ _ _ =>
      dsimp only [depth] at hd
      exact False.elim (by omega)
  | succ d ih =>
    intro t hd
    cases t with
    | leaf b =>
      dsimp only [allDTreesAtMost]
      exact inList_append_iff.mpr (Or.inl (ih (.leaf b) (Nat.zero_le d)))
    | branch i lo hi =>
      dsimp only [depth] at hd
      have hMax : natMax (depth lo) (depth hi) ≤ d := by omega
      have hLo : depth lo ≤ d := Nat.le_trans (natMax_ge_left _ _) hMax
      have hHi : depth hi ≤ d := Nat.le_trans (natMax_ge_right _ _) hMax
      dsimp only [allDTreesAtMost]
      apply inList_append_iff.mpr
      right
      apply inList_flatMap_of _ (mem_allFin i)
      apply inList_flatMap_of _ (ih lo hLo)
      exact inList_map_of _ (ih hi hHi)

private theorem allDTreesAtMost_depth_le {n : Nat} :
    ∀ (d : Nat) (t : DTree n), InList t (allDTreesAtMost n d) → depth t ≤ d
  | 0, t, ht => by
    cases ht with
    | inl h1 => subst h1; exact Nat.le_refl 0
    | inr h2 =>
      cases h2 with
      | inl h3 => subst h3; exact Nat.le_refl 0
      | inr hNil => exact False.elim hNil
  | d + 1, t, ht => by
    unfold allDTreesAtMost at ht
    cases inList_append_iff.mp ht with
    | inl hSub => exact Nat.le_trans (allDTreesAtMost_depth_le d t hSub) (Nat.le_succ d)
    | inr hBr =>
      rcases inList_flatMap_elim hBr with ⟨i, _, hLoMap⟩
      rcases inList_flatMap_elim hLoMap with ⟨lo, hLo, hHiMap⟩
      rcases inList_map_elim hHiMap with ⟨hi, hHi, rfl⟩
      unfold depth
      have h1 := allDTreesAtMost_depth_le d lo hLo
      have h2 := allDTreesAtMost_depth_le d hi hHi
      have hMax : natMax (depth lo) (depth hi) ≤ d := natMax_le h1 h2
      omega

private theorem computesBool_iff {n : Nat} (t : DTree n) (f : BoolFn n) :
    computesBool t f = true ↔ Computes t f := by
  unfold computesBool Computes
  refine ⟨fun h x => bool_beq_true (listAll_elim h x (mem_allBits x)),
          fun h => listAll_intro (fun x _ => bool_beq_of_eq (h x))⟩

private theorem queryDepth_le_of_computes {n : Nat} (f : BoolFn n) (t : DTree n)
    (hComp : Computes t f) : queryDepth f ≤ depth t := by
  unfold queryDepth
  match hle : Nat.ble (depth t) n with
  | true =>
    have hd : depth t ≤ 0 + n := by
      have h1 := nat_ble_true hle
      omega
    have hHas : hasDTreeOfDepthBool f (depth t) = true :=
      listAny_intro (mem_allDTreesAtMost (depth t) t (Nat.le_refl _))
        ((computesBool_iff t f).mpr hComp)
    exact firstTrueAux_le_of_true (hasDTreeOfDepthBool f) n 0 (depth t) (Nat.zero_le _) hd hHas
  | false =>
    have hgt : n < depth t := nat_ble_false hle
    have hBound := firstTrueAux_le_bound (hasDTreeOfDepthBool f) n 0
    omega

private def shiftDTree {n : Nat} : DTree n → DTree (n + 1)
  | .leaf b => .leaf b
  | .branch i lo hi =>
    .branch ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ (shiftDTree lo) (shiftDTree hi)

private theorem shiftDTree_depth {n : Nat} (t : DTree n) : depth (shiftDTree t) = depth t := by
  induction t with
  | leaf _ => rfl
  | branch _ lo hi ihLo ihHi =>
    unfold shiftDTree depth
    rw [ihLo, ihHi]

private theorem shiftDTree_eval {n : Nat} (t : DTree n) (x : Bits (n + 1)) :
    evalDTree (shiftDTree t) x = evalDTree t (fun j : Fin n => x ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) := by
  induction t with
  | leaf _ => rfl
  | branch i lo hi ihLo ihHi =>
    dsimp only [shiftDTree, evalDTree]
    cases x ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ with
    | false => exact ihLo
    | true => exact ihHi

private def fullDTree : (n : Nat) → BoolFn n → DTree n
  | 0, f => .leaf (f (fun i => Fin.elim0 i))
  | n + 1, f =>
    .branch ⟨0, Nat.zero_lt_succ n⟩
      (shiftDTree (fullDTree n (fun y => f (extendBit false y))))
      (shiftDTree (fullDTree n (fun y => f (extendBit true y))))

private theorem fullDTree_spec :
    ∀ (n : Nat) (f : BoolFn n), Computes (fullDTree n f) f ∧ depth (fullDTree n f) = n
  | 0, f => by
    refine ⟨fun x => ?_, rfl⟩
    dsimp only [fullDTree, evalDTree]
    have hx : (fun i : Fin 0 => Fin.elim0 i) = x := by
      funext i
      exact Fin.elim0 i
    rw [hx]
  | n + 1, f => by
    rcases fullDTree_spec n (fun y => f (extendBit false y)) with ⟨hComp0, hDep0⟩
    rcases fullDTree_spec n (fun y => f (extendBit true y)) with ⟨hComp1, hDep1⟩
    refine ⟨fun x => ?_, ?_⟩
    · dsimp only [fullDTree, evalDTree]
      let tailX : Bits n := fun j => x ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
      have hExt : extendBit (x ⟨0, Nat.zero_lt_succ n⟩) tailX = x := by
        funext i
        match i with
        | ⟨0, h0⟩ =>
          have hi0 : (⟨0, h0⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext rfl
          rw [hi0]
          rfl
        | ⟨k + 1, hk⟩ => rfl
      cases hb : x ⟨0, Nat.zero_lt_succ n⟩ with
      | false =>
        dsimp
        rw [shiftDTree_eval, hComp0 tailX]
        dsimp
        rw [hb] at hExt
        rw [hExt]
      | true =>
        dsimp
        rw [shiftDTree_eval, hComp1 tailX]
        dsimp
        rw [hb] at hExt
        rw [hExt]
    · dsimp only [fullDTree, depth]
      rw [shiftDTree_depth, shiftDTree_depth, hDep0, hDep1]
      dsimp only [natMax]
      rw [Nat.ble_eq_true_of_le (Nat.le_refl n)]
      dsimp
      omega

private theorem bs_le_queryDepth {n : Nat} (f : BoolFn n) :
    blockSensitivity f ≤ queryDepth f := by
  rcases fullDTree_spec n f with ⟨hCompFull, hDepFull⟩
  have hTop : hasDTreeOfDepthBool f (0 + n) = true := by
    have hIn := mem_allDTreesAtMost (0 + n) (fullDTree n f) (by omega)
    exact listAny_intro hIn ((computesBool_iff _ f).mpr hCompFull)
  have hAtQD : hasDTreeOfDepthBool f (queryDepth f) = true :=
    firstTrueAux_spec (hasDTreeOfDepthBool f) n 0 hTop
  rcases listAny_elim hAtQD with ⟨t, htIn, htComp⟩
  exact Nat.le_trans (bs_le_depth f t ((computesBool_iff t f).mp htComp))
    (allDTreesAtMost_depth_le (queryDepth f) t htIn)

private def findFinMatch : (M : Nat) → (Fin M → Bool) → Option (Fin M)
  | 0, _ => none
  | M + 1, pred =>
    let last : Fin (M + 1) := ⟨M, Nat.lt_succ_self M⟩
    match pred last with
    | true => some last
    | false =>
      match findFinMatch M (fun i => pred ⟨i.1, Nat.lt_succ_of_lt i.2⟩) with
      | some j => some ⟨j.1, Nat.lt_succ_of_lt j.2⟩
      | none => none

private theorem findFinMatch_some {M : Nat} {pred : Fin M → Bool} {idx : Fin M}
    (h : findFinMatch M pred = some idx) : pred idx = true := by
  induction M with
  | zero => nomatch h
  | succ M ih =>
    dsimp only [findFinMatch] at h
    cases hp : pred ⟨M, Nat.lt_succ_self M⟩ with
    | true =>
      rw [hp] at h
      dsimp at h
      injection h with hEq
      rw [← hEq]
      exact hp
    | false =>
      rw [hp] at h
      dsimp at h
      cases hSub : findFinMatch M (fun i => pred ⟨i.1, Nat.lt_succ_of_lt i.2⟩) with
      | none =>
        rw [hSub] at h
        nomatch h
      | some j =>
        rw [hSub] at h
        dsimp at h
        injection h with hEq
        rw [← hEq]
        exact ih hSub

private theorem findFinMatch_none {M : Nat} {pred : Fin M → Bool}
    (h : findFinMatch M pred = none) : ∀ i : Fin M, pred i = false := by
  induction M with
  | zero =>
    intro i
    exact Fin.elim0 i
  | succ M ih =>
    dsimp only [findFinMatch] at h
    cases hp : pred ⟨M, Nat.lt_succ_self M⟩ with
    | true =>
      rw [hp] at h
      nomatch h
    | false =>
      rw [hp] at h
      dsimp at h
      cases hSub : findFinMatch M (fun i => pred ⟨i.1, Nat.lt_succ_of_lt i.2⟩) with
      | some _ =>
        rw [hSub] at h
        nomatch h
      | none =>
        intro i
        match hEq : Nat.beq i.1 M with
        | true =>
          have hiEq : i = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext (nat_beq_true hEq)
          rw [hiEq]
          exact hp
        | false =>
          have hne : i.1 ≠ M := nat_beq_false hEq
          have hlt : i.1 < M := nat_lt_of_lt_succ_of_ne i.2 hne
          have hRec := ih hSub ⟨i.1, hlt⟩
          have hiCast : (⟨i.1, Nat.lt_succ_of_lt hlt⟩ : Fin (M + 1)) = i := Fin.ext rfl
          rw [hiCast] at hRec
          exact hRec

private def skipIdx {M : Nat} (skip : Fin (M + 1)) (j : Fin M) : Fin (M + 1) :=
  match Nat.ble skip.1 j.1 with
  | false => ⟨j.1, Nat.lt_succ_of_lt j.2⟩
  | true => ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩

private theorem skipIdx_ne {M : Nat} (skip : Fin (M + 1)) (j : Fin M) :
    skipIdx skip j ≠ skip := by
  unfold skipIdx
  match h : Nat.ble skip.1 j.1 with
  | false =>
    have hlt := nat_ble_false h
    intro heq
    have hval := congrArg Fin.val heq
    dsimp at hval
    omega
  | true =>
    have hle := nat_ble_true h
    intro heq
    have hval := congrArg Fin.val heq
    dsimp at hval
    omega

private theorem skipIdx_injective {M : Nat} (skip : Fin (M + 1)) {j1 j2 : Fin M}
    (hEq : skipIdx skip j1 = skipIdx skip j2) : j1 = j2 := by
  unfold skipIdx at hEq
  have hval := congrArg Fin.val hEq
  match h1 : Nat.ble skip.1 j1.1, h2 : Nat.ble skip.1 j2.1 with
  | false, false =>
    rw [h1, h2] at hval
    dsimp at hval
    exact Fin.ext hval
  | true, true =>
    rw [h1, h2] at hval
    dsimp at hval
    exact Fin.ext (Nat.succ.inj hval)
  | false, true =>
    rw [h1, h2] at hval
    dsimp at hval
    have ha := nat_ble_false h1
    have hb := nat_ble_true h2
    omega
  | true, false =>
    rw [h1, h2] at hval
    dsimp at hval
    have ha := nat_ble_true h1
    have hb := nat_ble_false h2
    omega

private theorem fin_card_le_of_injective :
    ∀ {B A : Nat} (φ : Fin A → Fin B), (∀ i j, φ i = φ j → i = j) → A ≤ B
  | 0, 0, _, _ => Nat.le_refl 0
  | 0, A + 1, φ, _ => Fin.elim0 (φ ⟨0, Nat.zero_lt_succ A⟩)
  | B + 1, 0, _, _ => Nat.zero_le (B + 1)
  | B + 1, A + 1, φ, hInj => by
    match hFind : findFinMatch (A + 1) (fun i => Nat.beq (φ i).1 B) with
    | none =>
      have hNoTop := findFinMatch_none hFind
      have hLtB : ∀ i : Fin (A + 1), (φ i).1 < B :=
        fun i => nat_lt_of_lt_succ_of_ne (φ i).2 (nat_beq_false (hNoTop i))
      let ψ : Fin (A + 1) → Fin B := fun i => ⟨(φ i).1, hLtB i⟩
      have hInjψ : ∀ i j, ψ i = ψ j → i = j := by
        intro i j hij
        have hv : (φ i).1 = (φ j).1 := congrArg (fun u : Fin B => u.1) hij
        exact hInj i j (Fin.ext hv)
      exact Nat.le_trans (fin_card_le_of_injective ψ hInjψ) (Nat.le_succ B)
    | some iStar =>
      have hiStarB : (φ iStar).1 = B := nat_beq_true (findFinMatch_some hFind)
      have hSkipLtB : ∀ j : Fin A, (φ (skipIdx iStar j)).1 < B := by
        intro j
        have hneIdx : skipIdx iStar j ≠ iStar := skipIdx_ne iStar j
        have hneVal : (φ (skipIdx iStar j)).1 ≠ B := by
          intro hEqB
          have hPhiEq : φ (skipIdx iStar j) = φ iStar :=
            Fin.ext (Eq.trans hEqB hiStarB.symm)
          exact hneIdx (hInj _ _ hPhiEq)
        exact nat_lt_of_lt_succ_of_ne (φ (skipIdx iStar j)).2 hneVal
      let ψ : Fin A → Fin B := fun j => ⟨(φ (skipIdx iStar j)).1, hSkipLtB j⟩
      have hInjψ : ∀ j1 j2, ψ j1 = ψ j2 → j1 = j2 := by
        intro j1 j2 hj
        have hv : (φ (skipIdx iStar j1)).1 = (φ (skipIdx iStar j2)).1 :=
          congrArg (fun u : Fin B => u.1) hj
        exact skipIdx_injective iStar (hInj _ _ (Fin.ext hv))
      exact Nat.succ_le_succ (fin_card_le_of_injective ψ hInjψ)

private def numLeaves {X Y : Type} : Protocol X Y → Nat
  | .leaf _ => 1
  | .alice _ lo hi => numLeaves lo + numLeaves hi
  | .bob _ lo hi => numLeaves lo + numLeaves hi

private theorem numLeaves_le_pow2_cost {X Y : Type} (P : Protocol X Y) :
    numLeaves P ≤ 2 ^ cost P := by
  induction P with
  | leaf _ => exact Nat.le_refl 1
  | alice _ lo hi ihLo ihHi =>
    unfold numLeaves cost
    have hLo : numLeaves lo ≤ 2 ^ natMax (cost lo) (cost hi) :=
      Nat.le_trans ihLo (pow2_mono (natMax_ge_left _ _))
    have hHi : numLeaves hi ≤ 2 ^ natMax (cost lo) (cost hi) :=
      Nat.le_trans ihHi (pow2_mono (natMax_ge_right _ _))
    have hPow : 2 ^ (1 + natMax (cost lo) (cost hi)) =
        2 ^ natMax (cost lo) (cost hi) + 2 ^ natMax (cost lo) (cost hi) := by
      rw [Nat.add_comm 1 _, Nat.pow_succ]
      omega
    omega
  | bob _ lo hi ihLo ihHi =>
    unfold numLeaves cost
    have hLo : numLeaves lo ≤ 2 ^ natMax (cost lo) (cost hi) :=
      Nat.le_trans ihLo (pow2_mono (natMax_ge_left _ _))
    have hHi : numLeaves hi ≤ 2 ^ natMax (cost lo) (cost hi) :=
      Nat.le_trans ihHi (pow2_mono (natMax_ge_right _ _))
    have hPow : 2 ^ (1 + natMax (cost lo) (cost hi)) =
        2 ^ natMax (cost lo) (cost hi) + 2 ^ natMax (cost lo) (cost hi) := by
      rw [Nat.add_comm 1 _, Nat.pow_succ]
      omega
    omega

private def leafIndex {X Y : Type} : (P : Protocol X Y) → X → Y → Fin (numLeaves P)
  | .leaf _, _, _ => ⟨0, Nat.zero_lt_succ 0⟩
  | .alice s lo hi, x, y =>
    match s x with
    | false =>
      let idx := leafIndex lo x y
      ⟨idx.1, Nat.lt_of_lt_of_le idx.2 (Nat.le_add_right _ _)⟩
    | true =>
      let idx := leafIndex hi x y
      ⟨numLeaves lo + idx.1, Nat.add_lt_add_left idx.2 (numLeaves lo)⟩
  | .bob s lo hi, x, y =>
    match s y with
    | false =>
      let idx := leafIndex lo x y
      ⟨idx.1, Nat.lt_of_lt_of_le idx.2 (Nat.le_add_right _ _)⟩
    | true =>
      let idx := leafIndex hi x y
      ⟨numLeaves lo + idx.1, Nat.add_lt_add_left idx.2 (numLeaves lo)⟩

private theorem same_leafIndex_eval_rect {X Y : Type} (P : Protocol X Y) :
    ∀ (x1 x2 : X) (y1 y2 : Y),
      leafIndex P x1 y1 = leafIndex P x2 y2 →
        evalProtocol P x1 y1 = evalProtocol P x2 y2 ∧
        evalProtocol P x1 y2 = evalProtocol P x1 y1 ∧
        evalProtocol P x2 y1 = evalProtocol P x1 y1 := by
  induction P with
  | leaf _ =>
    intro _ _ _ _ _
    exact ⟨rfl, rfl, rfl⟩
  | alice s lo hi ihLo ihHi =>
    intro x1 x2 y1 y2 hLeaf
    unfold leafIndex at hLeaf
    have hVal := congrArg Fin.val hLeaf
    unfold evalProtocol
    match hs1 : s x1, hs2 : s x2 with
    | false, false =>
      rw [hs1, hs2] at hVal
      dsimp at hVal
      exact ihLo x1 x2 y1 y2 (Fin.ext hVal)
    | true, true =>
      rw [hs1, hs2] at hVal
      dsimp at hVal
      have hSub : (leafIndex hi x1 y1).1 = (leafIndex hi x2 y2).1 := by omega
      exact ihHi x1 x2 y1 y2 (Fin.ext hSub)
    | false, true =>
      rw [hs1, hs2] at hVal
      dsimp at hVal
      have hLt := (leafIndex lo x1 y1).2
      omega
    | true, false =>
      rw [hs1, hs2] at hVal
      dsimp at hVal
      have hLt := (leafIndex lo x2 y2).2
      omega
  | bob s lo hi ihLo ihHi =>
    intro x1 x2 y1 y2 hLeaf
    unfold leafIndex at hLeaf
    have hVal := congrArg Fin.val hLeaf
    unfold evalProtocol
    match hs1 : s y1, hs2 : s y2 with
    | false, false =>
      rw [hs1, hs2] at hVal
      dsimp at hVal
      exact ihLo x1 x2 y1 y2 (Fin.ext hVal)
    | true, true =>
      rw [hs1, hs2] at hVal
      dsimp at hVal
      have hSub : (leafIndex hi x1 y1).1 = (leafIndex hi x2 y2).1 := by omega
      exact ihHi x1 x2 y1 y2 (Fin.ext hSub)
    | false, true =>
      rw [hs1, hs2] at hVal
      dsimp at hVal
      have hLt := (leafIndex lo x2 y2).2
      omega
    | true, false =>
      rw [hs1, hs2] at hVal
      dsimp at hVal
      have hLt := (leafIndex lo x1 y1).2
      omega

private theorem pow2_le_imp_le : ∀ {a b : Nat}, 2 ^ a ≤ 2 ^ b → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | a + 1, 0, h => by
    rw [Nat.pow_succ] at h
    have hp := pow2_pos a
    omega
  | a + 1, b + 1, h => by
    rw [Nat.pow_succ, Nat.pow_succ] at h
    have hSub : 2 ^ a ≤ 2 ^ b := by omega
    exact Nat.succ_le_succ (pow2_le_imp_le hSub)

theorem gadget_lift {n : Nat} (g : Gadget) (f : BoolFn n) (H : SimulationCert g f)
    (P : Protocol (GadgetX n g) (GadgetY n g)) (h : ComputesMatrix P (compose f g)) :
    queryDepth f * H.scale ≤ cost P := by
  let φ : Fin (2 ^ (H.witnessDepth * H.scale)) → Fin (numLeaves P) :=
    fun u => leafIndex P (H.foolingFamily u).1 (H.foolingFamily u).2
  have hInj : ∀ u v, φ u = φ v → u = v := by
    intro u v huv
    match hEq : Nat.beq u.1 v.1 with
    | true => exact Fin.ext (nat_beq_true hEq)
    | false =>
      have hne : u ≠ v := fun he => nat_beq_false hEq (congrArg Fin.val he)
      rcases same_leafIndex_eval_rect P (H.foolingFamily u).1 (H.foolingFamily v).1
        (H.foolingFamily u).2 (H.foolingFamily v).2 huv with ⟨h1, h2, h3⟩
      rw [h, h] at h1
      rw [h, h] at h2
      rw [h, h] at h3
      exact False.elim (H.transcriptSeparated u v hne ⟨h1, h2, h3⟩)
  have hCardLe : 2 ^ (H.witnessDepth * H.scale) ≤ numLeaves P :=
    fin_card_le_of_injective φ hInj
  have hPowLe : 2 ^ (H.witnessDepth * H.scale) ≤ 2 ^ cost P :=
    Nat.le_trans hCardLe (numLeaves_le_pow2_cost P)
  have hWitLe : H.witnessDepth * H.scale ≤ cost P := pow2_le_imp_le hPowLe
  have hQdLe : queryDepth f ≤ H.witnessDepth :=
    Nat.le_trans (queryDepth_le_of_computes f H.upperTree H.upperComputes) H.upperDepthLe
  exact Nat.le_trans (Nat.mul_le_mul_right H.scale hQdLe) hWitLe

-- Concrete all-`n` `NEQ_2` over `OR_n` gadget lift & `#n31` / `K31` rejection

private def halfNat : Nat → Nat
  | 0 => 0
  | 1 => 0
  | k + 2 => halfNat k + 1

private def mod2Nat : Nat → Nat
  | 0 => 0
  | 1 => 1
  | k + 2 => mod2Nat k

private theorem half_mod2_spec :
    ∀ u : Nat, u = 2 * halfNat u + mod2Nat u ∧ mod2Nat u ≤ 1
  | 0 => ⟨rfl, Nat.zero_le 1⟩
  | 1 => ⟨rfl, Nat.le_refl 1⟩
  | k + 2 => by
    rcases half_mod2_spec k with ⟨hEq, hLe⟩
    unfold halfNat mod2Nat
    refine ⟨?_, hLe⟩
    omega

private def div4Nat (u : Nat) : Nat :=
  halfNat (halfNat u)

private def mod4Fin (u : Nat) : Fin 4 :=
  ⟨mod2Nat u + 2 * mod2Nat (halfNat u), by
    have h1 := (half_mod2_spec u).2
    have h2 := (half_mod2_spec (halfNat u)).2
    omega⟩

private theorem div4_mod4_spec (u : Nat) :
    u = 4 * div4Nat u + (mod4Fin u).1 ∧ (mod4Fin u).1 < 4 := by
  unfold div4Nat mod4Fin
  have h1 := (half_mod2_spec u).1
  have h2 := (half_mod2_spec (halfNat u)).1
  have hb1 := (half_mod2_spec u).2
  have hb2 := (half_mod2_spec (halfNat u)).2
  refine ⟨?_, ?_⟩
  · dsimp
    omega
  · dsimp
    omega

private def decode4Vec : (n : Nat) → Nat → (Fin n → Fin 4)
  | 0, _, i => Fin.elim0 i
  | n + 1, u, i =>
    match i with
    | ⟨0, _⟩ => mod4Fin u
    | ⟨k + 1, hk⟩ => decode4Vec n (div4Nat u) ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private theorem decode4Vec_injective :
    ∀ (n : Nat) {u v : Nat},
      u < 2 ^ (n * 2) → v < 2 ^ (n * 2) →
      (∀ i : Fin n, decode4Vec n u i = decode4Vec n v i) → u = v
  | 0, u, v, hu, hv, _ => by
    have h20 : 2 ^ (0 * 2) = 1 := rfl
    rw [h20] at hu hv
    omega
  | n + 1, u, v, hu, hv, hAll => by
    have hPow : 2 ^ ((n + 1) * 2) = 4 * 2 ^ (n * 2) := by
      have hMul : (n + 1) * 2 = n * 2 + 2 := by omega
      rw [hMul, Nat.pow_succ, Nat.pow_succ]
      omega
    rw [hPow] at hu hv
    rcases div4_mod4_spec u with ⟨huEq, huMod⟩
    rcases div4_mod4_spec v with ⟨hvEq, hvMod⟩
    have hModEq : mod4Fin u = mod4Fin v := hAll ⟨0, Nat.zero_lt_succ n⟩
    have hModVal : (mod4Fin u).1 = (mod4Fin v).1 := congrArg Fin.val hModEq
    have hDivU : div4Nat u < 2 ^ (n * 2) := by omega
    have hDivV : div4Nat v < 2 ^ (n * 2) := by omega
    have hTail : ∀ j : Fin n, decode4Vec n (div4Nat u) j = decode4Vec n (div4Nat v) j :=
      fun j => hAll ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
    have hDivEq := decode4Vec_injective n hDivU hDivV hTail
    omega

private theorem orFn_allFalse (n : Nat) : orFn (fun _ : Fin n => false) = false := by
  unfold orFn
  have hFalse : ∀ (xs : List (Fin n)), listAny (fun _ : Fin n => false) xs = false := by
    intro xs
    induction xs with
    | nil => rfl
    | cons _ rest ih => exact ih
  exact hFalse (allFin n)

private theorem orFn_singleton_true {n : Nat} (b : Fin n) :
    orFn (flipBlock (fun _ : Fin n => false) (fun i => Nat.beq i.1 b.1)) = true := by
  unfold orFn
  apply listAny_intro (mem_allFin b)
  dsimp only [flipBlock]
  rw [Nat.beq_refl b.1]
  rfl

private theorem filter_all_true_length {α : Type} (p : α → Bool) (xs : List α)
    (hAll : ∀ a, InList a xs → p a = true) : (listFilter p xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    unfold listFilter
    rw [hAll a (Or.inl rfl)]
    exact congrArg (· + 1) (ih (fun x hx => hAll x (Or.inr hx)))

private theorem orFn_bs_and_queryDepth (n : Nat) :
    blockSensitivity (orFn (n := n)) = n ∧ queryDepth (orFn (n := n)) = n := by
  let x0 : Bits n := fun _ => false
  let idCol : Fin n → Fin (n + 1) := fun i => ⟨i.1, Nat.lt_succ_of_lt i.2⟩
  have hSensLen : (sensitiveFromColoring (orFn (n := n)) x0 idCol).length = n := by
    unfold sensitiveFromColoring
    rw [filter_all_true_length]
    · unfold blocksOfColoring
      rw [listMap_length, allFin_length n]
    · intro B hB
      unfold blocksOfColoring at hB
      rcases inList_map_elim hB with ⟨b, _, rfl⟩
      have h0 : orFn x0 = false := orFn_allFalse n
      have h1 : orFn (flipBlock x0 (fun i : Fin n => Nat.beq (idCol i).1 b.1)) = true :=
        orFn_singleton_true b
      rw [h0, h1]
      rfl
  have hInMax : InList n
      (listFlatMap (fun x =>
        listMap (fun col => (sensitiveFromColoring (orFn (n := n)) x col).length)
          (allFinMaps n (n + 1))) (allBits n)) := by
    apply inList_flatMap_of _ (mem_allBits x0)
    have hm := inList_map_of (fun col => (sensitiveFromColoring (orFn (n := n)) x0 col).length)
      (mem_allFinMaps idCol)
    rw [hSensLen] at hm
    exact hm
  have hBsGe : n ≤ blockSensitivity (orFn (n := n)) := le_listMax_of_inList hInMax
  have hBsLeQd : blockSensitivity (orFn (n := n)) ≤ queryDepth (orFn (n := n)) :=
    bs_le_queryDepth (orFn (n := n))
  rcases fullDTree_spec n (orFn (n := n)) with ⟨hCompFull, hDepFull⟩
  have hQdLe : queryDepth (orFn (n := n)) ≤ n := by
    have h := queryDepth_le_of_computes (orFn (n := n)) (fullDTree n (orFn (n := n))) hCompFull
    rw [hDepFull] at h
    exact h
  exact ⟨by omega, by omega⟩

private theorem compose_or_neq2_diag {n : Nat} (v : Fin n → Fin 4) :
    compose (orFn (n := n)) neq2Gadget v v = false := by
  unfold compose neq2Gadget
  have hSame : (fun i : Fin n => !(Nat.beq (v i).1 (v i).1)) = (fun _ => false) := by
    funext i
    rw [Nat.beq_refl (v i).1]
    rfl
  rw [hSame]
  exact orFn_allFalse n

private def neq2OrSimCert (n : Nat) : SimulationCert neq2Gadget (orFn (n := n)) where
  scale := 2
  scalePos := by omega
  zeroX := ⟨0, Nat.zero_lt_succ 3⟩
  zeroY := ⟨0, Nat.zero_lt_succ 3⟩
  zeroEval := rfl
  oneX := ⟨0, Nat.zero_lt_succ 3⟩
  oneY := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
  oneEval := rfl
  witnessDepth := n
  upperTree := fullDTree n (orFn (n := n))
  upperComputes := (fullDTree_spec n (orFn (n := n))).1
  upperDepthLe := by
    rw [(fullDTree_spec n (orFn (n := n))).2]
    exact Nat.le_refl n
  foolingFamily := fun u => (decode4Vec n u.1, decode4Vec n u.1)
  transcriptSeparated := by
    intro u v huv hSame
    have hDiagU : compose (orFn (n := n)) neq2Gadget (decode4Vec n u.1) (decode4Vec n u.1) = false :=
      compose_or_neq2_diag (decode4Vec n u.1)
    match hFind : findFinMatch n (fun i => !(Nat.beq (decode4Vec n u.1 i).1 (decode4Vec n v.1 i).1)) with
    | none =>
      have hAllFalse := findFinMatch_none hFind
      have hAllEq : ∀ i : Fin n, decode4Vec n u.1 i = decode4Vec n v.1 i := by
        intro i
        have h1 := hAllFalse i
        match hEq : Nat.beq (decode4Vec n u.1 i).1 (decode4Vec n v.1 i).1 with
        | true => exact Fin.ext (nat_beq_true hEq)
        | false =>
          rw [hEq] at h1
          exact Bool.noConfusion h1
      have huvVal : u.1 = v.1 := decode4Vec_injective n u.2 v.2 hAllEq
      exact huv (Fin.ext huvVal)
    | some iDiff =>
      have hiDiffTrue : !(Nat.beq (decode4Vec n u.1 iDiff).1 (decode4Vec n v.1 iDiff).1) = true :=
        findFinMatch_some hFind
      have hCrossTrue : compose (orFn (n := n)) neq2Gadget (decode4Vec n u.1) (decode4Vec n v.1) = true := by
        unfold compose orFn neq2Gadget
        exact listAny_intro (mem_allFin iDiff) hiDiffTrue
      have hCrossEq := hSame.2.1
      rw [hCrossTrue, hDiagU] at hCrossEq
      exact Bool.noConfusion hCrossEq

theorem neq2_or_concrete_gadget_lift (n : Nat) :
    blockSensitivity (orFn (n := n)) = n ∧
    queryDepth (orFn (n := n)) = n ∧
    ∃ H : SimulationCert neq2Gadget (orFn (n := n)),
      H.scale = 2 ∧
      ∀ P : Protocol (GadgetX n neq2Gadget) (GadgetY n neq2Gadget),
        ComputesMatrix P (compose (orFn (n := n)) neq2Gadget) →
          2 * n ≤ cost P := by
  rcases orFn_bs_and_queryDepth n with ⟨hBs, hQd⟩
  refine ⟨hBs, hQd, neq2OrSimCert n, rfl, ?_⟩
  intro P hComp
  have hLift := gadget_lift neq2Gadget (orFn (n := n)) (neq2OrSimCert n) P hComp
  have hScale : (neq2OrSimCert n).scale = 2 := rfl
  rw [hQd, hScale, Nat.mul_comm n 2] at hLift
  exact hLift

theorem k31_constant_zero_bit_gadget_lift_rejected (n : Nat) :
    (SimulationCert constZeroGadget (orFn (n := n)) → False) ∧
    (∀ (g : Gadget) (f : BoolFn n) (H : SimulationCert g f), H.scale ≠ 0) ∧
    (∃ P : Protocol (GadgetX (n + 1) constZeroGadget) (GadgetY (n + 1) constZeroGadget),
      ComputesMatrix P (compose (orFn (n := n + 1)) constZeroGadget) ∧
      cost P = 0 ∧
      1 ≤ queryDepth (orFn (n := n + 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro H
    have h1 := H.oneEval
    unfold constZeroGadget at h1
    exact Bool.noConfusion h1
  · intro _ _ H hZero
    have hPos := H.scalePos
    omega
  · refine ⟨.leaf false, ?_, rfl, ?_⟩
    · intro x y
      unfold evalProtocol compose constZeroGadget
      exact (orFn_allFalse (n + 1)).symm
    · rw [(orFn_bs_and_queryDepth (n + 1)).2]
      omega

-- ============================================================================
-- Pillar B Proofs: `sym_eval_poly_int_exact`, `sym_eval_correct`, `compile_capp`,
-- `compiler_nonvacuous`, `k32_exponential_blowup_compiler_rejected`,
-- `fast_sat_compiler_does_not_force_largeness`
-- ============================================================================

private theorem evalSubsetList_empty {n : Nat} (x : Bits n) (is : List (Fin n)) :
    evalSubsetList (fun _ => false) x is = 1 := by
  induction is with
  | nil => rfl
  | cons _ rest ih =>
    dsimp only [evalSubsetList]
    rw [ih]
    rfl

private theorem evalSubsetMono_empty {n : Nat} (x : Bits n) :
    evalSubsetMono (fun _ => false) x = 1 :=
  evalSubsetList_empty x (allFin n)

private theorem evalSubsetList_union {n : Nat} (S1 S2 : Fin n → Bool) (x : Bits n)
    (is : List (Fin n)) :
    evalSubsetList (unionSubset S1 S2) x is =
      evalSubsetList S1 x is * evalSubsetList S2 x is := by
  induction is with
  | nil => rfl
  | cons i rest ih =>
    dsimp only [evalSubsetList]
    rw [ih]
    dsimp only [unionSubset]
    have hFactor :
        (match S1 i || S2 i with | false => (1 : Int) | true => boolToInt (x i)) =
          (match S1 i with | false => (1 : Int) | true => boolToInt (x i)) *
          (match S2 i with | false => (1 : Int) | true => boolToInt (x i)) := by
      cases S1 i <;> cases S2 i <;> cases x i <;> rfl
    rw [hFactor]
    let a1 : Int := match S1 i with | false => 1 | true => boolToInt (x i)
    let a2 : Int := match S2 i with | false => 1 | true => boolToInt (x i)
    let b1 : Int := evalSubsetList S1 x rest
    let b2 : Int := evalSubsetList S2 x rest
    change (a1 * a2) * (b1 * b2) = (a1 * b1) * (a2 * b2)
    rw [Int.mul_assoc a1 a2 (b1 * b2), ← Int.mul_assoc a2 b1 b2,
        Int.mul_comm a2 b1, Int.mul_assoc b1 a2 b2, ← Int.mul_assoc a1 b1 (a2 * b2)]

private theorem evalSubsetMono_union {n : Nat} (S1 S2 : Fin n → Bool) (x : Bits n) :
    evalSubsetMono (unionSubset S1 S2) x = evalSubsetMono S1 x * evalSubsetMono S2 x :=
  evalSubsetList_union S1 S2 x (allFin n)

private theorem evalPolyInt_add {n : Nat} (p q : MultiPoly n) (x : Bits n) :
    evalPolyInt (polyAdd p q) x = evalPolyInt p x + evalPolyInt q x := by
  dsimp only [polyAdd]
  induction p with
  | nil =>
    dsimp only [List.nil_append, evalPolyInt]
    rw [Int.zero_add]
  | cons t rest ih =>
    rcases t with ⟨S, c⟩
    dsimp only [List.cons_append, evalPolyInt]
    rw [ih, Int.add_assoc]

private theorem evalPolyInt_mulTerm {n : Nat} (S1 : Fin n → Bool) (c1 : Int)
    (q : MultiPoly n) (x : Bits n) :
    evalPolyInt (polyMulTerm S1 c1 q) x = (c1 * evalSubsetMono S1 x) * evalPolyInt q x := by
  induction q with
  | nil =>
    dsimp only [polyMulTerm, evalPolyInt]
    rw [Int.mul_zero]
  | cons t rest ih =>
    rcases t with ⟨S2, c2⟩
    dsimp only [polyMulTerm, evalPolyInt]
    rw [evalSubsetMono_union, ih, Int.mul_add]
    have hTerm : (c1 * c2) * (evalSubsetMono S1 x * evalSubsetMono S2 x) =
        (c1 * evalSubsetMono S1 x) * (c2 * evalSubsetMono S2 x) := by
      rw [Int.mul_assoc c1 c2 _, ← Int.mul_assoc c2 (evalSubsetMono S1 x) _,
          Int.mul_comm c2 (evalSubsetMono S1 x),
          Int.mul_assoc (evalSubsetMono S1 x) c2 _, ← Int.mul_assoc c1 _ _]
    rw [hTerm]

private theorem evalPolyInt_mul {n : Nat} (p q : MultiPoly n) (x : Bits n) :
    evalPolyInt (polyMul p q) x = evalPolyInt p x * evalPolyInt q x := by
  induction p with
  | nil =>
    dsimp only [polyMul, evalPolyInt]
    rw [Int.zero_mul]
  | cons t rest ih =>
    rcases t with ⟨S1, c1⟩
    dsimp only [polyMul, evalPolyInt]
    change evalPolyInt (polyAdd (polyMulTerm S1 c1 q) (polyMul rest q)) x =
      (c1 * evalSubsetMono S1 x + evalPolyInt rest x) * evalPolyInt q x
    rw [evalPolyInt_add, evalPolyInt_mulTerm, ih, Int.add_mul]

private theorem evalSubsetList_singleton {n : Nat} (i0 : Fin n) (x : Bits n)
    (is : List (Fin n)) (hU : UniqueList is) (hIn : InList i0 is) :
    evalSubsetList (fun j => Nat.beq j.1 i0.1) x is = boolToInt (x i0) := by
  induction is with
  | nil => exact False.elim hIn
  | cons k rest ih =>
    rcases hU with ⟨hHead, hTail⟩
    unfold evalSubsetList
    cases hIn with
    | inl hk =>
      subst hk
      rw [Nat.beq_refl i0.1]
      have hRestOne : evalSubsetList (fun j => Nat.beq j.1 i0.1) x rest = 1 := by
        have hNoMatch : ∀ j, InList j rest → Nat.beq j.1 i0.1 = false := by
          intro j hj
          apply nat_beq_of_ne
          intro hval
          exact hHead j hj (Fin.ext hval.symm)
        clear hHead hTail ih
        induction rest with
        | nil => rfl
        | cons u us ihOne =>
          unfold evalSubsetList
          rw [hNoMatch u (Or.inl rfl), ihOne (fun v hv => hNoMatch v (Or.inr hv))]
          rfl
      rw [hRestOne, Int.mul_one]
    | inr hRest =>
      have hne : Nat.beq k.1 i0.1 = false := by
        apply nat_beq_of_ne
        intro hval
        exact hHead i0 hRest (Fin.ext hval)
      rw [hne, ih hTail hRest, Int.one_mul]

private theorem evalSubsetMono_singleton {n : Nat} (i0 : Fin n) (x : Bits n) :
    evalSubsetMono (fun j => Nat.beq j.1 i0.1) x = boolToInt (x i0) :=
  evalSubsetList_singleton i0 x (allFin n) (allFin_unique n) (mem_allFin i0)

private theorem compileLit_correct {n : Nat} (lit : Fin n × Bool) (x : Bits n) :
    evalPolyInt (compileLit lit) x = boolToInt (evalLit lit x) := by
  rcases lit with ⟨i0, pol⟩
  cases pol with
  | true =>
    dsimp only [compileLit, evalLit, evalPolyInt]
    rw [evalSubsetMono_singleton]
    cases x i0 <;> rfl
  | false =>
    dsimp only [compileLit, evalLit, evalPolyInt]
    rw [evalSubsetMono_empty, evalSubsetMono_singleton]
    cases x i0 <;> rfl

private theorem compileConj_correct {n : Nat} (ls : List (Fin n × Bool)) (x : Bits n) :
    evalPolyInt (compileConj ls) x = boolToInt (evalConj ls x) := by
  induction ls with
  | nil =>
    dsimp only [compileConj, evalConj, evalPolyInt]
    rw [evalSubsetMono_empty]
    rfl
  | cons l rest ih =>
    dsimp only [compileConj, evalConj]
    rw [evalPolyInt_mul, compileLit_correct, ih]
    cases evalLit l x <;> cases evalConj rest x <;> rfl

private theorem compileNewton_correct {n : Nat} :
    ∀ (conjs : List (List (Fin n × Bool))) (g : Nat → Int) (x : Bits n),
      evalPolyInt (compileNewton g (listMap compileConj conjs)) x = g (countTrueConjs conjs x)
  | [], g, x => by
    dsimp only [listMap, compileNewton, countTrueConjs, evalPolyInt]
    rw [evalSubsetMono_empty, Int.mul_one, Int.add_zero]
  | c :: cs, g, x => by
    dsimp only [listMap, compileNewton, countTrueConjs]
    rw [evalPolyInt_add, evalPolyInt_mul, compileConj_correct]
    rw [compileNewton_correct cs g x]
    rw [compileNewton_correct cs (fun s => g (s + 1) - g s) x]
    cases evalConj c x with
    | false =>
      dsimp only [boolToInt, boolToNat]
      rw [Nat.zero_add]
      omega
    | true =>
      dsimp only [boolToInt, boolToNat]
      rw [Nat.add_comm 1 (countTrueConjs cs x)]
      omega

theorem sym_eval_poly_int_exact {n : Nat} (c : SymPlus n) :
    (∀ x : Bits n, evalPolyInt (compilePoly c) x = boolToInt (evalSym c x)) ∧
    sumCubePoly (compilePoly c) = sumCubeSym c := by
  have hPt : ∀ x : Bits n, evalPolyInt (compilePoly c) x = boolToInt (evalSym c x) := by
    intro x
    unfold compilePoly evalSym
    exact compileNewton_correct c.andGates (fun s => boolToInt (c.outer s)) x
  refine ⟨hPt, ?_⟩
  unfold sumCubePoly sumCubeSym
  have hMapEq : listMap (fun y => evalPolyInt (compilePoly c) y) (allBits n) =
      listMap (fun y => boolToInt (evalSym c y)) (allBits n) := by
    have hFun : (fun y => evalPolyInt (compilePoly c) y) = (fun y => boolToInt (evalSym c y)) := by
      funext y
      exact hPt y
    rw [hFun]
  rw [hMapEq]

theorem sym_eval_correct {n : Nat} (c : SymPlus n) (x : Bits n) :
    evalPoly (compilePoly c) x = evalSym c x := by
  unfold evalPoly
  rw [(sym_eval_poly_int_exact c).1 x]
  cases evalSym c x <;> rfl

private theorem intLtBool_true_of_lt {a b : Int} (h : a < b) : intLtBool a b = true := by
  unfold intLtBool
  have hPos : 0 < b - a := by omega
  match hd : b - a with
  | .ofNat 0 =>
    rw [hd] at hPos
    nomatch hPos
  | .ofNat (_ + 1) => rfl
  | .negSucc _ =>
    rw [hd] at hPos
    nomatch hPos

private theorem intLtBool_false_of_le {a b : Int} (h : b ≤ a) : intLtBool a b = false := by
  unfold intLtBool
  have hNonPos : b - a ≤ 0 := by omega
  match hd : b - a with
  | .ofNat 0 => rfl
  | .ofNat (_ + 1) =>
    rw [hd] at hNonPos
    nomatch hNonPos
  | .negSucc _ => rfl

theorem compile_capp (F : WilliamsFrame) (h : FastSATCompiler F) :
    CAPPWitness F := by
  refine ⟨h.strictSavings, ?_⟩
  intro f w hGood
  refine ⟨?_, h.simulatesInSavedCost w⟩
  intro x
  unfold williamsCappSim
  let C := F.compileVerifier w x
  let p := compilePoly C
  have hSumEq : sumCubePoly p = sumCubeSym C := (sym_eval_poly_int_exact C).2
  rcases h.polySumErrorBound p with ⟨hLo, hHi⟩
  have hGap := h.scoreGap
  cases hfx : f x with
  | false =>
    have hSnd : sumCubeSym C ≤ F.sound := h.goodWitnessSound f w x hGood hfx
    have hEstLe : F.fastPolySumEstimate p ≤ F.sound + F.err := by omega
    exact intLtBool_false_of_le hEstLe
  | true =>
    have hCmp : F.complete ≤ sumCubeSym C := h.goodWitnessComplete f w x hGood hfx
    have hEstGt : F.sound + F.err < F.fastPolySumEstimate p := by omega
    exact intLtBool_true_of_lt hEstGt

private def noisyPolySum3 (p : MultiPoly 3) : Int :=
  sumCubePoly p +
    (match isPosInt (sumCubePoly p) with
     | true => -1
     | false => 0)

private theorem exists_certifiedWilliamsFrame :
    ∃ W : CertifiedWilliamsFrame, W.frame.compileOverhead = 2 ∧ W.frame.bruteForceBudget = 8 := by
  let F0 : WilliamsFrame :=
    { varCount := 3
    , Input := Fin 4
    , Witness := Bool
    , target := fun x => Nat.beq x.1 1 || Nat.beq x.1 3
    , Small := fun f => (∀ x : Fin 4, f x = false) ∨ (∀ x : Fin 4, f x = true)
    , EasyWitness := fun f => (∀ x : Fin 4, f x = false) ∨ (∀ x : Fin 4, f x = true)
    , GoodWitness := fun f w => ∀ x : Fin 4, f x = w
    , compileVerifier := fun w _ => { outer := fun _ => w, andGates := [] }
    , fastPolySumEstimate := noisyPolySum3
    , compileOverhead := 2
    , fastEvalCost := 3
    , bruteForceBudget := 8
    , sound := 0
    , complete := 8
    , err := 1
    , SimulatesWithin := fun budget sim => budget < 8 → ∃ b : Bool, ∀ x : Fin 4, sim x = b }
  have hFast0 : FastSATCompiler F0 := by
    refine ⟨by decide, ?_, by decide, ?_, ?_, ?_⟩
    · intro p
      dsimp only [F0, noisyPolySum3]
      cases isPosInt (sumCubePoly p) with
      | false =>
        dsimp
        exact ⟨by omega, by omega⟩
      | true =>
        dsimp
        exact ⟨by omega, by omega⟩
    · intro f w x hGood hfx
      dsimp only [F0] at hGood ⊢
      have hw : w = false := Eq.trans (hGood x).symm hfx
      subst hw
      have hZero : sumCubeSym ({ outer := fun _ => false, andGates := [] } : SymPlus 3) = 0 := rfl
      rw [hZero]
      exact Int.le_refl 0
    · intro f w x hGood hfx
      dsimp only [F0] at hGood ⊢
      have hw : w = true := Eq.trans (hGood x).symm hfx
      subst hw
      have hEight : sumCubeSym ({ outer := fun _ => true, andGates := [] } : SymPlus 3) = 8 := rfl
      rw [hEight]
      exact Int.le_refl 8
    · intro w _
      refine ⟨intLtBool (0 + 1) (noisyPolySum3 (compilePoly ({ outer := fun _ => w, andGates := [] } : SymPlus 3))), ?_⟩
      intro _
      rfl
  let W0 : CertifiedWilliamsFrame :=
    { frame := F0
    , inhabitedSmallFn := fun _ => false
    , smallInhabited := Or.inl (fun _ => rfl)
    , nonzeroEstimatorError := by
        let pTrue : MultiPoly 3 := compilePoly ({ outer := fun _ => true, andGates := [] } : SymPlus 3)
        refine ⟨pTrue, ?_⟩
        have hEst : noisyPolySum3 pTrue = 7 := rfl
        have hTrue : sumCubePoly pTrue = 8 := rfl
        change noisyPolySum3 pTrue ≠ sumCubePoly pTrue
        rw [hEst, hTrue]
        omega
    , fastCompiler := hFast0
    , smallImpliesEasy := fun _ h => h
    , easyHasGoodWitness := by
        intro f hEasy
        cases hEasy with
        | inl h0 => exact ⟨false, h0⟩
        | inr h1 => exact ⟨true, h1⟩
    , diagonalHierarchy := by
        intro cost sim hCost hSim
        rcases hSim hCost with ⟨b, hb⟩
        cases b with
        | false =>
          let x1 : Fin 4 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
          refine ⟨x1, ?_⟩
          rw [hb x1]
          intro hc
          exact Bool.noConfusion hc
        | true =>
          let x0 : Fin 4 := ⟨0, Nat.zero_lt_succ 3⟩
          refine ⟨x0, ?_⟩
          rw [hb x0]
          intro hc
          exact Bool.noConfusion hc
    , targetNotSmall := by
        intro hSmall
        have hCapp := compile_capp F0 hFast0
        have hGoodEx : ∃ w : Bool, F0.GoodWitness F0.target w := by
          cases hSmall with
          | inl h0 => exact ⟨false, h0⟩
          | inr h1 => exact ⟨true, h1⟩
        rcases hGoodEx with ⟨w, hw⟩
        rcases hCapp.simulatesGoodWitness F0.target w hw with ⟨hEq, hSim⟩
        have hDiag : ∃ x : Fin 4, williamsCappSim F0 w x ≠ F0.target x := by
          rcases hSim hCapp.strictSavings with ⟨b, hb⟩
          cases b with
          | false =>
            let x1 : Fin 4 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
            refine ⟨x1, ?_⟩
            rw [hb x1]
            intro hc
            exact Bool.noConfusion hc
          | true =>
            let x0 : Fin 4 := ⟨0, Nat.zero_lt_succ 3⟩
            refine ⟨x0, ?_⟩
            rw [hb x0]
            intro hc
            exact Bool.noConfusion hc
        rcases hDiag with ⟨x, hNe⟩
        exact hNe (hEq x) }
  exact ⟨W0, rfl, rfl⟩

theorem compiler_nonvacuous :
    Nonempty CertifiedWilliamsFrame := by
  rcases exists_certifiedWilliamsFrame with ⟨W0, _, _⟩
  exact ⟨W0⟩

theorem k32_exponential_blowup_compiler_rejected :
    ∃ F : WilliamsFrame,
      F.bruteForceBudget ≤ F.compileOverhead ∧
      (∀ (w : F.Witness) (x : F.Input) (y : Bits F.varCount),
        evalPoly (compilePoly (F.compileVerifier w x)) y = evalSym (F.compileVerifier w x) y) ∧
      ¬ FastSATCompiler F ∧
      ¬ CAPPWitness F := by
  let blownFrame : WilliamsFrame :=
    { varCount := 3
    , Input := Fin 4
    , Witness := Bool
    , target := fun x => Nat.beq x.1 1 || Nat.beq x.1 3
    , Small := fun f => (∀ x : Fin 4, f x = false) ∨ (∀ x : Fin 4, f x = true)
    , EasyWitness := fun f => (∀ x : Fin 4, f x = false) ∨ (∀ x : Fin 4, f x = true)
    , GoodWitness := fun f w => ∀ x : Fin 4, f x = w
    , compileVerifier := fun w _ => { outer := fun _ => w, andGates := [] }
    , fastPolySumEstimate := noisyPolySum3
    , compileOverhead := 8
    , fastEvalCost := 3
    , bruteForceBudget := 8
    , sound := 0
    , complete := 8
    , err := 1
    , SimulatesWithin := fun budget sim => budget < 8 → ∃ b : Bool, ∀ x : Fin 4, sim x = b }
  refine ⟨blownFrame, Nat.le_refl 8, ?_, ?_, ?_⟩
  · intro w x y
    exact sym_eval_correct (blownFrame.compileVerifier w x) y
  · intro hFast
    have hs := hFast.strictSavings
    dsimp [blownFrame] at hs
    omega
  · intro hCapp
    have hs := hCapp.strictSavings
    dsimp [blownFrame] at hs
    omega

private theorem countTrueTT_singleton_aux {N : Nat} (k : Fin N) :
    ∀ (xs : List (Fin N)),
      UniqueList xs → InList k xs →
      sumNatList (listMap (fun f : Fin N => boolToNat (Nat.beq f.1 k.1)) xs) = 1
  | [], _, hIn => False.elim hIn
  | a :: rest, hU, hIn => by
    rcases hU with ⟨hHead, hTail⟩
    dsimp only [listMap, sumNatList]
    cases hIn with
    | inl hEq =>
      subst hEq
      rw [Nat.beq_refl k.1]
      have hZero : sumNatList (listMap (fun f : Fin N => boolToNat (Nat.beq f.1 k.1)) rest) = 0 := by
        have hNeAll : ∀ u, InList u rest → k ≠ u := hHead
        clear hHead hTail
        induction rest with
        | nil => rfl
        | cons u us ih =>
          dsimp only [listMap, sumNatList]
          have hne : u.1 ≠ k.1 := fun hv => hNeAll u (Or.inl rfl) (Fin.ext hv.symm)
          rw [nat_beq_of_ne hne]
          change 0 + sumNatList (listMap (fun f : Fin N => boolToNat (Nat.beq f.1 k.1)) us) = 0
          rw [Nat.zero_add]
          exact ih (fun v hv => hNeAll v (Or.inr hv))
      change 1 + sumNatList (listMap (fun f : Fin N => boolToNat (Nat.beq f.1 k.1)) rest) = 1
      rw [hZero]
    | inr hRest =>
      have hne : a.1 ≠ k.1 := fun hv => hHead k hRest (Fin.ext hv)
      rw [nat_beq_of_ne hne]
      change 0 + sumNatList (listMap (fun f : Fin N => boolToNat (Nat.beq f.1 k.1)) rest) = 1
      rw [Nat.zero_add]
      exact countTrueTT_singleton_aux k rest hTail hRest

theorem fast_sat_compiler_does_not_force_largeness :
    ∃ (W : CertifiedWilliamsFrame) (P : TruthTableProperty 16) (inC : CircuitClass 16),
      FastSATCompiler W.frame ∧
      UsefulAgainst P inC ∧
      (∃ f : TruthTable 16, P f = true) ∧
      ∀ q : Nat, q ≤ 15 → ¬ LargeAt P q := by
  rcases exists_certifiedWilliamsFrame with ⟨W0, _, _⟩
  let f6 : Fin 16 := ⟨6, by decide⟩
  let sparseP : TruthTableProperty 16 := fun f => Nat.beq f.1 f6.1
  let constClass : CircuitClass 16 := fun f => f.1 = 0 ∨ f.1 = 15
  refine ⟨W0, sparseP, constClass, W0.fastCompiler, ?_, ?_, ?_⟩
  · intro f hf
    dsimp only [sparseP, f6]
    cases hf with
    | inl h0 =>
      rw [h0]
      rfl
    | inr h15 =>
      rw [h15]
      rfl
  · exact ⟨f6, Nat.beq_refl 6⟩
  · intro q hq hLarge
    rcases hLarge with ⟨_, hBound⟩
    have hCount : countTrueTT sparseP = 1 :=
      countTrueTT_singleton_aux f6 (allFin 16) (allFin_unique 16) (mem_allFin f6)
    rw [hCount] at hBound
    omega

-- ============================================================================
-- Pillar C Proofs: `gram_ldlt_certifies_sos_square_nonneg`,
-- `pseudoExpect_sos_refutation_impossible`,
-- `parity_xor2_degree2_sos_and_negative_pivot_witness`
-- ============================================================================

private theorem expsEq_refl {v : Nat} (e : Exps v) : expsEq e e = true := by
  unfold expsEq
  exact listAll_intro (fun i _ => Nat.beq_refl (e i))

private theorem expsEq_eq {v : Nat} {e1 e2 : Exps v} (h : expsEq e1 e2 = true) : e1 = e2 := by
  funext i
  exact nat_beq_true (listAll_elim h i (mem_allFin i))

private theorem expsEq_false_of_ne {v : Nat} {e1 e2 : Exps v} (h : e1 ≠ e2) :
    expsEq e1 e2 = false := by
  match hb : expsEq e1 e2 with
  | false => rfl
  | true => exact False.elim (h (expsEq_eq hb))

private theorem evalFunctional_append {v : Nat} (μ : Exps v → Int) (P Q : SoSPoly v) :
    evalFunctional μ (P ++ Q) = evalFunctional μ P + evalFunctional μ Q := by
  induction P with
  | nil =>
    dsimp only [List.nil_append, evalFunctional]
    rw [Int.zero_add]
  | cons t rest ih =>
    rcases t with ⟨e, c⟩
    dsimp only [List.cons_append, evalFunctional]
    rw [ih, Int.add_assoc]

private theorem evalFunctional_scale {v : Nat} (μ : Exps v → Int) (k : Int) (P : SoSPoly v) :
    evalFunctional μ (sosPolyScale k P) = k * evalFunctional μ P := by
  induction P with
  | nil =>
    unfold sosPolyScale evalFunctional
    rw [Int.mul_zero]
  | cons t rest ih =>
    rcases t with ⟨e, c⟩
    unfold sosPolyScale evalFunctional
    rw [ih, Int.mul_add, Int.mul_assoc]

private def dedupExps {v : Nat} : List (Exps v) → List (Exps v)
  | [] => []
  | e :: es =>
    match listAny (fun e' => expsEq e e') es with
    | true => dedupExps es
    | false => e :: dedupExps es

private theorem dedupExps_mem {v : Nat} (e : Exps v) :
    ∀ (es : List (Exps v)), InList e es → InList e (dedupExps es)
  | [], h => False.elim h
  | x :: xs, h => by
    unfold dedupExps
    cases h with
    | inl hEq =>
      subst hEq
      match hAny : listAny (fun e' => expsEq e e') xs with
      | true =>
        rcases listAny_elim hAny with ⟨e', he'In, he'Eq⟩
        rw [expsEq_eq he'Eq]
        exact dedupExps_mem e' xs he'In
      | false => exact Or.inl rfl
    | inr hTail =>
      match listAny (fun e' => expsEq x e') xs with
      | true => exact dedupExps_mem e xs hTail
      | false => exact Or.inr (dedupExps_mem e xs hTail)

private theorem dedupExps_unique {v : Nat} :
    ∀ (es : List (Exps v)), UniqueList (dedupExps es)
  | [] => trivial
  | e :: es => by
    unfold dedupExps
    match hAny : listAny (fun e' => expsEq e e') es with
    | true => exact dedupExps_unique es
    | false =>
      refine ⟨?_, dedupExps_unique es⟩
      intro y hy heq
      subst heq
      have hNo := listAny_false_elim hAny
      -- `InList e (dedupExps es)` implies `InList e es`
      have hSub : ∀ (zs : List (Exps v)), InList e (dedupExps zs) → InList e zs := by
        intro zs hInD
        induction zs with
        | nil => exact False.elim hInD
        | cons z rest ih =>
          dsimp only [dedupExps] at hInD
          cases hZ : listAny (fun e' => expsEq z e') rest with
          | true =>
            rw [hZ] at hInD
            exact Or.inr (ih hInD)
          | false =>
            rw [hZ] at hInD
            cases hInD with
            | inl hz => exact Or.inl hz
            | inr hr => exact Or.inr (ih hr)
      have hInEs := hSub es hy
      have hFalse := hNo e hInEs
      rw [expsEq_refl e] at hFalse
      exact Bool.noConfusion hFalse

private theorem single_term_support_sum {v : Nat} (μ : Exps v → Int) (e : Exps v) (c : Int) :
    ∀ (S : List (Exps v)),
      UniqueList S → InList e S →
      sumListInt (listMap (fun m => (match expsEq e m with | true => c | false => 0) * μ m) S) =
        c * μ e
  | [], _, hIn => False.elim hIn
  | m :: ms, hU, hIn => by
    rcases hU with ⟨hHead, hTail⟩
    unfold listMap sumListInt
    cases hIn with
    | inl hEq =>
      subst hEq
      rw [expsEq_refl e]
      have hZeroRest :
          sumListInt (listMap (fun m' => (match expsEq e m' with | true => c | false => 0) * μ m') ms) = 0 := by
        have hNeAll : ∀ m', InList m' ms → e ≠ m' := hHead
        clear hHead hTail
        induction ms with
        | nil => rfl
        | cons m' rest ih =>
          unfold listMap sumListInt
          rw [expsEq_false_of_ne (hNeAll m' (Or.inl rfl)), Int.zero_mul,
              ih (fun u hu => hNeAll u (Or.inr hu))]
          rfl
      rw [hZeroRest, Int.add_zero]
    | inr hRest =>
      have hne : e ≠ m := fun hem => hHead e hRest hem.symm
      rw [expsEq_false_of_ne hne, Int.zero_mul, Int.zero_add]
      exact single_term_support_sum μ e c ms hTail hRest

private theorem sumListInt_map_add {α : Type} (f g : α → Int) (xs : List α) :
    sumListInt (listMap (fun a => f a + g a) xs) =
      sumListInt (listMap f xs) + sumListInt (listMap g xs) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    unfold listMap sumListInt
    rw [ih]
    omega

private theorem sumListInt_map_scale {α : Type} (k : Int) (f : α → Int) (xs : List α) :
    sumListInt (listMap (fun a => k * f a) xs) = k * sumListInt (listMap f xs) := by
  induction xs with
  | nil =>
    unfold listMap sumListInt
    rw [Int.mul_zero]
  | cons a rest ih =>
    unfold listMap sumListInt
    rw [ih, Int.mul_add]

private theorem sumListInt_coeffAt_nil {v : Nat} (μ : Exps v → Int) (S : List (Exps v)) :
    sumListInt (listMap (fun m => coeffAt ([] : SoSPoly v) m * μ m) S) = 0 := by
  induction S with
  | nil => rfl
  | cons m rest ih =>
    dsimp only [listMap, sumListInt, coeffAt]
    rw [Int.zero_mul, Int.zero_add]
    exact ih

private theorem evalFunctional_eq_support_sum {v : Nat} (μ : Exps v → Int)
    (S : List (Exps v)) (hU : UniqueList S) :
    ∀ (R : SoSPoly v),
      (∀ ec, InList ec R → InList ec.1 S) →
      sumListInt (listMap (fun m => coeffAt R m * μ m) S) = evalFunctional μ R
  | [], _ => sumListInt_coeffAt_nil μ S
  | (e, c) :: ts, hSupp => by
    dsimp only [evalFunctional]
    have hSplit :
        listMap (fun m => coeffAt ((e, c) :: ts) m * μ m) S =
          listMap (fun m =>
            (match expsEq e m with | true => c | false => 0) * μ m + coeffAt ts m * μ m) S := by
      have hFun :
          (fun m => coeffAt ((e, c) :: ts) m * μ m) =
            (fun m => (match expsEq e m with | true => c | false => 0) * μ m + coeffAt ts m * μ m) := by
        funext m
        dsimp only [coeffAt]
        rw [Int.add_mul]
      rw [hFun]
    rw [hSplit, sumListInt_map_add]
    rw [single_term_support_sum μ e c S hU (hSupp (e, c) (Or.inl rfl))]
    rw [evalFunctional_eq_support_sum μ S hU ts (fun ec hec => hSupp ec (Or.inr hec))]

private theorem evalFunctional_congr {v : Nat} {μ : Exps v → Int} {P Q : SoSPoly v}
    (hEq : PolyEq P Q) : evalFunctional μ P = evalFunctional μ Q := by
  let S := dedupExps (listMap Prod.fst (P ++ Q))
  have hUS : UniqueList S := dedupExps_unique _
  have hSuppP : ∀ ec, InList ec P → InList ec.1 S := by
    intro ec hec
    exact dedupExps_mem ec.1 _ (inList_map_of Prod.fst (inList_append_iff.mpr (Or.inl hec)))
  have hSuppQ : ∀ ec, InList ec Q → InList ec.1 S := by
    intro ec hec
    exact dedupExps_mem ec.1 _ (inList_map_of Prod.fst (inList_append_iff.mpr (Or.inr hec)))
  rw [← evalFunctional_eq_support_sum μ S hUS P hSuppP,
      ← evalFunctional_eq_support_sum μ S hUS Q hSuppQ]
  have hFun : (fun m => coeffAt P m * μ m) = (fun m => coeffAt Q m * μ m) := by
    funext m
    rw [hEq m]
  rw [hFun]

private theorem evalFunctional_mul_basis_lists {v r : Nat}
    (μ : Exps v → Int) (basis : Fin r → Exps v) (qCoeffs : Fin r → Int)
    (xs ys : List (Fin r)) :
    evalFunctional μ (sosPolyMul (listMap (fun i => (basis i, qCoeffs i)) xs)
                                 (listMap (fun j => (basis j, qCoeffs j)) ys)) =
      sumListInt (listMap (fun i =>
        sumListInt (listMap (fun j =>
          qCoeffs i * qCoeffs j * μ (addExps (basis i) (basis j))) ys)) xs) := by
  induction xs with
  | nil => rfl
  | cons i restX ihX =>
    dsimp only [listMap, sosPolyMul, sumListInt]
    rw [evalFunctional_append, ihX]
    have hTerm :
        evalFunctional μ (sosPolyMulTerm (basis i) (qCoeffs i)
          (listMap (fun j => (basis j, qCoeffs j)) ys)) =
          sumListInt (listMap (fun j =>
            qCoeffs i * qCoeffs j * μ (addExps (basis i) (basis j))) ys) := by
      clear ihX restX
      induction ys with
      | nil => rfl
      | cons j restY ihY =>
        dsimp only [listMap, sosPolyMulTerm, evalFunctional, sumListInt]
        rw [ihY]
    rw [hTerm]

private theorem double_sum_factor_single_col {r : Nat}
    (qCoeffs col : Fin r → Int) (da : Int) (xs ys : List (Fin r)) :
    sumListInt (listMap (fun i =>
      sumListInt (listMap (fun j =>
        qCoeffs i * qCoeffs j * (da * col i * col j)) ys)) xs) =
      da * (sumListInt (listMap (fun i => qCoeffs i * col i) xs) *
            sumListInt (listMap (fun j => qCoeffs j * col j) ys)) := by
  have hInner : ∀ i : Fin r,
      sumListInt (listMap (fun j => qCoeffs i * qCoeffs j * (da * col i * col j)) ys) =
        (da * (qCoeffs i * col i)) * sumListInt (listMap (fun j => qCoeffs j * col j) ys) := by
    intro i
    rw [← sumListInt_map_scale]
    have hFun :
        (fun j => qCoeffs i * qCoeffs j * (da * col i * col j)) =
          (fun j => (da * (qCoeffs i * col i)) * (qCoeffs j * col j)) := by
      funext j
      -- commute/associate 5 integer factors cleanly:
      have h1 : da * col i * col j = (da * col i) * col j := rfl
      rw [h1]
      have h2 : qCoeffs i * qCoeffs j * ((da * col i) * col j) =
          qCoeffs i * (qCoeffs j * ((da * col i) * col j)) := Int.mul_assoc _ _ _
      rw [h2]
      have h3 : qCoeffs j * ((da * col i) * col j) =
          (da * col i) * (qCoeffs j * col j) := by
        rw [← Int.mul_assoc (qCoeffs j) (da * col i) (col j),
            Int.mul_comm (qCoeffs j) (da * col i),
            Int.mul_assoc (da * col i) (qCoeffs j) (col j)]
      rw [h3]
      rw [← Int.mul_assoc (qCoeffs i) (da * col i) (qCoeffs j * col j)]
      have h4 : qCoeffs i * (da * col i) = da * (qCoeffs i * col i) := by
        rw [← Int.mul_assoc (qCoeffs i) da (col i),
            Int.mul_comm (qCoeffs i) da,
            Int.mul_assoc da (qCoeffs i) (col i)]
      rw [h4]
    rw [hFun]
  induction xs with
  | nil =>
    unfold listMap sumListInt
    rw [Int.zero_mul, Int.mul_zero]
  | cons i restX ihX =>
    dsimp only [listMap, sumListInt]
    rw [hInner i, ihX]
    let S := sumListInt (listMap (fun j => qCoeffs j * col j) ys)
    let A := sumListInt (listMap (fun u => qCoeffs u * col u) restX)
    change (da * (qCoeffs i * col i)) * S + da * (A * S) = da * ((qCoeffs i * col i + A) * S)
    rw [Int.add_mul, Int.mul_add, Int.mul_assoc da (qCoeffs i * col i) S]

private theorem double_sum_ldlt_decomp {r : Nat}
    (qCoeffs : Fin r → Int) (L : Fin r → Fin r → Int) (D : Fin r → Int)
    (xs ys zs : List (Fin r)) :
    sumListInt (listMap (fun i =>
      sumListInt (listMap (fun j =>
        qCoeffs i * qCoeffs j * sumListInt (listMap (fun a => D a * L i a * L j a) zs)) ys)) xs) =
      sumListInt (listMap (fun a =>
        D a * (sumListInt (listMap (fun i => qCoeffs i * L i a) xs) *
               sumListInt (listMap (fun j => qCoeffs j * L j a) ys))) zs) := by
  induction zs with
  | nil =>
    dsimp only [listMap, sumListInt]
    have hRowZero : ∀ (u : Fin r) (ws : List (Fin r)),
        sumListInt (listMap (fun j => qCoeffs u * qCoeffs j * 0) ws) = 0 := by
      intro u ws
      induction ws with
      | nil => rfl
      | cons j restY ihY =>
        dsimp only [listMap, sumListInt]
        rw [Int.mul_zero, Int.zero_add, ihY]
    induction xs with
    | nil => rfl
    | cons i restX ihX =>
      dsimp only [listMap, sumListInt]
      rw [hRowZero i ys, ihX]
      rfl
  | cons a restZ ihZ =>
    have hSplitOuter :
        listMap (fun i =>
          sumListInt (listMap (fun j =>
            qCoeffs i * qCoeffs j *
              sumListInt (listMap (fun b => D b * L i b * L j b) (a :: restZ))) ys)) xs =
        listMap (fun i =>
          sumListInt (listMap (fun j => qCoeffs i * qCoeffs j * (D a * L i a * L j a)) ys) +
          sumListInt (listMap (fun j =>
            qCoeffs i * qCoeffs j *
              sumListInt (listMap (fun b => D b * L i b * L j b) restZ)) ys)) xs := by
      have hFun :
          (fun i =>
            sumListInt (listMap (fun j =>
              qCoeffs i * qCoeffs j *
                sumListInt (listMap (fun b => D b * L i b * L j b) (a :: restZ))) ys)) =
          (fun i =>
            sumListInt (listMap (fun j => qCoeffs i * qCoeffs j * (D a * L i a * L j a)) ys) +
            sumListInt (listMap (fun j =>
              qCoeffs i * qCoeffs j *
                sumListInt (listMap (fun b => D b * L i b * L j b) restZ)) ys)) := by
        funext i
        rw [← sumListInt_map_add]
        have hInFun :
            (fun j =>
              qCoeffs i * qCoeffs j *
                sumListInt (listMap (fun b => D b * L i b * L j b) (a :: restZ))) =
            (fun j =>
              qCoeffs i * qCoeffs j * (D a * L i a * L j a) +
              qCoeffs i * qCoeffs j *
                sumListInt (listMap (fun b => D b * L i b * L j b) restZ)) := by
          funext j
          dsimp only [listMap, sumListInt]
          rw [Int.mul_add]
        rw [hInFun]
      rw [hFun]
    rw [hSplitOuter, sumListInt_map_add, ihZ]
    dsimp only [listMap, sumListInt]
    rw [double_sum_factor_single_col qCoeffs (fun u => L u a) (D a) xs ys]

private theorem sumListInt_nonneg {xs : List Int}
    (h : ∀ x, InList x xs → 0 ≤ x) : 0 ≤ sumListInt xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons x rest ih =>
    unfold sumListInt
    have hx := h x (Or.inl rfl)
    have hr := ih (fun y hy => h y (Or.inr hy))
    omega

private theorem int_nonneg_of_not_isPosInt_neg {z : Int} (h : isPosInt (-z) = false) : 0 ≤ z := by
  cases z with
  | ofNat n => exact Int.natCast_nonneg n
  | negSucc _ => nomatch h

private theorem int_lt_zero_of_isPosInt_neg {z : Int} (h : isPosInt (-z) = true) : z < 0 := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => nomatch h
    | succ _ => nomatch h
  | negSucc k => exact Int.negSucc_lt_zero k

private theorem int_mul_self_nonneg (z : Int) : 0 ≤ z * z := by
  cases h : isPosInt (-z) with
  | false =>
    have hz : 0 ≤ z := int_nonneg_of_not_isPosInt_neg h
    exact Int.mul_nonneg hz hz
  | true =>
    have hlt : z < 0 := int_lt_zero_of_isPosInt_neg h
    have hnz : 0 ≤ -z := by omega
    have hEq : (-z) * (-z) = z * z := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← hEq]
    exact Int.mul_nonneg hnz hnz

theorem gram_ldlt_certifies_sos_square_nonneg {v r : Nat}
    (μ : Exps v → Int) (basis : Fin r → Exps v)
    (sCong : Int) (L : Fin r → Fin r → Int) (D : Fin r → Int)
    (hCert : ValidGramLDLT μ basis sCong L D) (qCoeffs : Fin r → Int) :
    0 ≤ evalFunctional μ (sosPolyMul (basisPoly basis qCoeffs) (basisPoly basis qCoeffs)) := by
  rcases hCert with ⟨hSCong, hD, hEq⟩
  unfold basisPoly
  rw [evalFunctional_mul_basis_lists]
  let val := sumListInt (listMap (fun i =>
    sumListInt (listMap (fun j =>
      qCoeffs i * qCoeffs j * μ (addExps (basis i) (basis j))) (allFin r))) (allFin r))
  have hScaled :
      sCong * val =
        sumListInt (listMap (fun a =>
          D a * (sumListInt (listMap (fun i => qCoeffs i * L i a) (allFin r)) *
                 sumListInt (listMap (fun j => qCoeffs j * L j a) (allFin r)))) (allFin r)) := by
    dsimp [val]
    rw [← sumListInt_map_scale]
    have hPush :
        listMap (fun i =>
          sCong * sumListInt (listMap (fun j =>
            qCoeffs i * qCoeffs j * μ (addExps (basis i) (basis j))) (allFin r))) (allFin r) =
        listMap (fun i =>
          sumListInt (listMap (fun j =>
            qCoeffs i * qCoeffs j *
              sumListInt (listMap (fun a => D a * L i a * L j a) (allFin r))) (allFin r))) (allFin r) := by
      have hFun1 :
          (fun i =>
            sCong * sumListInt (listMap (fun j =>
              qCoeffs i * qCoeffs j * μ (addExps (basis i) (basis j))) (allFin r))) =
          (fun i =>
            sumListInt (listMap (fun j =>
              qCoeffs i * qCoeffs j *
                sumListInt (listMap (fun a => D a * L i a * L j a) (allFin r))) (allFin r))) := by
        funext i
        rw [← sumListInt_map_scale]
        have hFun2 :
            (fun j => sCong * (qCoeffs i * qCoeffs j * μ (addExps (basis i) (basis j)))) =
            (fun j =>
              qCoeffs i * qCoeffs j *
                sumListInt (listMap (fun a => D a * L i a * L j a) (allFin r))) := by
          funext j
          have hAssoc : sCong * (qCoeffs i * qCoeffs j * μ (addExps (basis i) (basis j))) =
              qCoeffs i * qCoeffs j * (sCong * μ (addExps (basis i) (basis j))) := by
            rw [← Int.mul_assoc sCong (qCoeffs i * qCoeffs j) _,
                Int.mul_comm sCong (qCoeffs i * qCoeffs j),
                Int.mul_assoc (qCoeffs i * qCoeffs j) sCong _]
          rw [hAssoc, hEq i j]
          rfl
        rw [hFun2]
      rw [hFun1]
    rw [hPush]
    exact double_sum_ldlt_decomp qCoeffs L D (allFin r) (allFin r) (allFin r)
  have hRHSNonneg : 0 ≤ sCong * val := by
    rw [hScaled]
    apply sumListInt_nonneg
    intro term hTerm
    rcases inList_map_elim hTerm with ⟨a, _, rfl⟩
    exact Int.mul_nonneg (hD a)
      (int_mul_self_nonneg (sumListInt (listMap (fun i => qCoeffs i * L i a) (allFin r))))
  cases hNeg : isPosInt (-val) with
  | false => exact int_nonneg_of_not_isPosInt_neg hNeg
  | true =>
    have hValNeg : val < 0 := int_lt_zero_of_isPosInt_neg hNeg
    have hProdNeg : sCong * val < 0 := Int.mul_neg_of_pos_of_neg hSCong hValNeg
    omega

private theorem expandSquares_eval_nonneg {v : Nat} (d : Nat) (μ : Exps v → Int)
    (hSquares : ∀ q : SoSPoly v, sosPolyDeg q * 2 ≤ d → 0 ≤ evalFunctional μ (sosPolyMul q q)) :
    ∀ (sqs : List (Int × SoSPoly v)),
      (∀ wq, InList wq sqs → 0 ≤ wq.1 ∧ sosPolyDeg wq.2 * 2 ≤ d) →
      0 ≤ evalFunctional μ (expandSquares sqs)
  | [], _ => Int.le_refl 0
  | (w, q) :: rest, hValid => by
    unfold expandSquares
    rw [evalFunctional_append, evalFunctional_scale]
    rcases hValid (w, q) (Or.inl rfl) with ⟨hw, hq⟩
    have h1 : 0 ≤ w * evalFunctional μ (sosPolyMul q q) := Int.mul_nonneg hw (hSquares q hq)
    have h2 := expandSquares_eval_nonneg d μ hSquares rest (fun wq hwq => hValid wq (Or.inr hwq))
    omega

private theorem expandIdeal_eval_zero {v : Nat} (d : Nat)
    (axioms : List (SoSPoly v)) (μ : Exps v → Int)
    (hIdeal : ∀ (m f : SoSPoly v),
      InList f axioms → sosPolyDeg m + sosPolyDeg f ≤ d → evalFunctional μ (sosPolyMul m f) = 0) :
    ∀ (its : List (SoSPoly v × SoSPoly v)),
      (∀ mf, InList mf its → InList mf.2 axioms ∧ sosPolyDeg mf.1 + sosPolyDeg mf.2 ≤ d) →
      evalFunctional μ (expandIdeal its) = 0
  | [], _ => rfl
  | (m, f) :: rest, hValid => by
    unfold expandIdeal
    rw [evalFunctional_append]
    rcases hValid (m, f) (Or.inl rfl) with ⟨hf, hDeg⟩
    rw [hIdeal m f hf hDeg,
        expandIdeal_eval_zero d axioms μ hIdeal rest (fun mf hmf => hValid mf (Or.inr hmf))]
    rfl

theorem pseudoExpect_sos_refutation_impossible {v : Nat} (d : Nat)
    (axioms : List (SoSPoly v)) (μ : Exps v → Int)
    (hNorm : 0 < evalFunctional μ [(zeroExps v, 1)])
    (hSquares : ∀ q : SoSPoly v, sosPolyDeg q * 2 ≤ d → 0 ≤ evalFunctional μ (sosPolyMul q q))
    (hIdeal : ∀ (m f : SoSPoly v),
      InList f axioms → sosPolyDeg m + sosPolyDeg f ≤ d → evalFunctional μ (sosPolyMul m f) = 0) :
    SoSRefutation d axioms → False := by
  intro R
  have hMuOne : 0 < μ (zeroExps v) := by
    dsimp only [evalFunctional] at hNorm
    omega
  have hLHS : evalFunctional μ [(zeroExps v, -R.refScale)] < 0 := by
    dsimp only [evalFunctional]
    have hPosProd : 0 < R.refScale * μ (zeroExps v) := Int.mul_pos R.refScalePos hMuOne
    have hNegMul : (-R.refScale) * μ (zeroExps v) = -(R.refScale * μ (zeroExps v)) :=
      Int.neg_mul R.refScale (μ (zeroExps v))
    rw [hNegMul]
    omega
  have hEq := evalFunctional_congr (μ := μ) R.refutationEq
  rw [evalFunctional_append] at hEq
  have hSq := expandSquares_eval_nonneg d μ hSquares R.squares R.squaresValid
  have hId := expandIdeal_eval_zero d axioms μ hIdeal R.idealTerms R.idealValid
  omega

-- Concrete 3-Spin XOR-2 / Parity-Cut Degree-2 SoS Lower Bound & Negative-Pivot Rejection

private theorem isPosInt_iff_pos (z : Int) : isPosInt z = true ↔ 0 < z := by
  cases z with
  | ofNat n =>
    cases n with
    | zero =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · nomatch h
      · nomatch h
    | succ k => exact ⟨fun _ => Int.ofNat_succ_pos k, fun _ => rfl⟩
  | negSucc k =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · nomatch h
    · nomatch h

private theorem not_isPosInt_neg_iff_nonneg (z : Int) : (!isPosInt (-z)) = true ↔ 0 ≤ z := by
  cases z with
  | ofNat n =>
    refine ⟨fun _ => Int.natCast_nonneg n, fun _ => ?_⟩
    cases n <;> rfl
  | negSucc k =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · nomatch h
    · nomatch h

private theorem validGramLDLT_of_bool {v r : Nat}
    {μ : Exps v → Int} {basis : Fin r → Exps v}
    {sCong : Int} {L : Fin r → Fin r → Int} {D : Fin r → Int}
    (h : validGramLDLTBool μ basis sCong L D = true) :
    ValidGramLDLT μ basis sCong L D := by
  unfold validGramLDLTBool at h
  rcases bool_and_true h with ⟨h12, hMat⟩
  rcases bool_and_true h12 with ⟨hS, hDPiv⟩
  refine ⟨(isPosInt_iff_pos sCong).mp hS, ?_, ?_⟩
  · intro a
    exact (not_isPosInt_neg_iff_nonneg (D a)).mp (listAll_elim hDPiv a (mem_allFin a))
  · intro i j
    have hi := listAll_elim hMat i (mem_allFin i)
    have hij := listAll_elim hi j (mem_allFin j)
    exact of_decide_eq_true hij

private theorem int_sq_eq_one_iff {x : Int} (h : x * x = 1) : x = 1 ∨ x = -1 := by
  match hLe1 : intLtBool 1 x with
  | true =>
    -- `2 ≤ x` -> `4 ≤ x * x`
    have hx2 : 2 ≤ x := by
      unfold intLtBool at hLe1
      have hp := (isPosInt_iff_pos (x - 1)).mp hLe1
      omega
    have h4 : 4 ≤ x * x := by
      have hSub : 2 * 2 ≤ x * x := Int.mul_le_mul hx2 hx2 (by omega) (by omega)
      exact hSub
    omega
  | false =>
    have hxLe1 : x ≤ 1 := by
      match hGt : intLtBool 1 x with
      | true => exact Bool.noConfusion (Eq.trans hGt.symm hLe1)
      | false =>
        unfold intLtBool at hGt
        cases hd : x - 1 with
        | ofNat n =>
          cases n with
          | zero =>
            have h0 : x - 1 = 0 := hd
            omega
          | succ _ =>
            rw [hd] at hGt
            nomatch hGt
        | negSucc k =>
          have hn : x - 1 < 0 := by
            rw [hd]
            exact Int.negSucc_lt_zero k
          omega
    match hLtNeg1 : intLtBool x (-1) with
    | true =>
      have hxNeg2 : x ≤ -2 := by
        unfold intLtBool at hLtNeg1
        have hp := (isPosInt_iff_pos (-1 - x)).mp hLtNeg1
        omega
      have hPos2 : 2 ≤ -x := by omega
      have h4 : 4 ≤ (-x) * (-x) := Int.mul_le_mul hPos2 hPos2 (by omega) (by omega)
      have hNegSq : (-x) * (-x) = x * x := by
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      rw [hNegSq] at h4
      omega
    | false =>
      have hxGeNeg1 : -1 ≤ x := by
        unfold intLtBool at hLtNeg1
        cases hd : -1 - x with
        | ofNat n =>
          cases n with
          | zero =>
            have h0 : -1 - x = 0 := hd
            omega
          | succ _ =>
            rw [hd] at hLtNeg1
            nomatch hLtNeg1
        | negSucc k =>
          have hn : -1 - x < 0 := by
            rw [hd]
            exact Int.negSucc_lt_zero k
          omega
      have hCases : x = -1 ∨ (x = 0 ∨ x = 1) := by
        match hEqNeg1 : decide (x = -1) with
        | true => exact Or.inl (of_decide_eq_true hEqNeg1)
        | false =>
          have hne1 : x ≠ -1 := of_decide_eq_false hEqNeg1
          match hEq0 : decide (x = 0) with
          | true => exact Or.inr (Or.inl (of_decide_eq_true hEq0))
          | false =>
            have hne0 : x ≠ 0 := of_decide_eq_false hEq0
            have hx1 : x = 1 := by omega
            exact Or.inr (Or.inr hx1)
      cases hCases with
      | inl hm1 => exact Or.inr hm1
      | inr h01 =>
        cases h01 with
        | inl h0 =>
          rw [h0] at h
          omega
        | inr hp1 => exact Or.inl hp1

private def f3_0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
private def f3_1 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
private def f3_2 : Fin 3 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩

private def f4b_0 : Fin 4 := ⟨0, Nat.zero_lt_succ 3⟩
private def f4b_1 : Fin 4 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
private def f4b_2 : Fin 4 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩
private def f4b_3 : Fin 4 := ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0)))⟩

private theorem int_pow_zero_eq (a : Int) : a ^ (0 : Nat) = 1 := Int.pow_zero a

private theorem int_pow_one_eq (a : Int) : a ^ (1 : Nat) = a := by
  rw [Int.pow_succ, Int.pow_zero, Int.one_mul]

private theorem int_pow_two_eq (a : Int) : a ^ (2 : Nat) = a * a := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]

private theorem parityXor2_unsatisfiable_int (z : Fin 3 → Int) :
    ¬ (∀ f, InList f parityXor2Axioms → evalSoSPolyAt f z = 0) := by
  intro hAll
  have hAx0 := hAll [(varExp3 0 2, 1), (zeroExps 3, -1)] (Or.inl rfl)
  have hAx1 := hAll [(varExp3 1 2, 1), (zeroExps 3, -1)] (Or.inr (Or.inl rfl))
  have hAx2 := hAll [(varExp3 2 2, 1), (zeroExps 3, -1)] (Or.inr (Or.inr (Or.inl rfl)))
  have hAx3 := hAll [(pairExp3 0 1, 2), (pairExp3 1 2, 2), (pairExp3 0 2, 2), (zeroExps 3, 3)]
    (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  dsimp only [evalSoSPolyAt, evalExpsAt, allFin, listMap, prodIntList, varExp3, pairExp3, zeroExps] at hAx0 hAx1 hAx2 hAx3
  dsimp at hAx0 hAx1 hAx2 hAx3
  have hz0Sq : z f3_0 * z f3_0 = 1 := by
    change 1 * ((z f3_0 ^ (2 : Nat)) * ((z f3_1 ^ (0 : Nat)) * ((z f3_2 ^ (0 : Nat)) * 1))) +
      ((-1) * ((z f3_0 ^ (0 : Nat)) * ((z f3_1 ^ (0 : Nat)) * ((z f3_2 ^ (0 : Nat)) * 1))) + 0) = 0 at hAx0
    rw [int_pow_two_eq, int_pow_zero_eq, int_pow_zero_eq, int_pow_zero_eq] at hAx0
    omega
  have hz1Sq : z f3_1 * z f3_1 = 1 := by
    change 1 * ((z f3_0 ^ (0 : Nat)) * ((z f3_1 ^ (2 : Nat)) * ((z f3_2 ^ (0 : Nat)) * 1))) +
      ((-1) * ((z f3_0 ^ (0 : Nat)) * ((z f3_1 ^ (0 : Nat)) * ((z f3_2 ^ (0 : Nat)) * 1))) + 0) = 0 at hAx1
    rw [int_pow_two_eq, int_pow_zero_eq, int_pow_zero_eq, int_pow_zero_eq] at hAx1
    omega
  have hz2Sq : z f3_2 * z f3_2 = 1 := by
    change 1 * ((z f3_0 ^ (0 : Nat)) * ((z f3_1 ^ (0 : Nat)) * ((z f3_2 ^ (2 : Nat)) * 1))) +
      ((-1) * ((z f3_0 ^ (0 : Nat)) * ((z f3_1 ^ (0 : Nat)) * ((z f3_2 ^ (0 : Nat)) * 1))) + 0) = 0 at hAx2
    rw [int_pow_two_eq, int_pow_zero_eq, int_pow_zero_eq, int_pow_zero_eq] at hAx2
    omega
  change 2 * ((z f3_0 ^ (1 : Nat)) * ((z f3_1 ^ (1 : Nat)) * ((z f3_2 ^ (0 : Nat)) * 1))) +
    (2 * ((z f3_0 ^ (0 : Nat)) * ((z f3_1 ^ (1 : Nat)) * ((z f3_2 ^ (1 : Nat)) * 1))) +
     (2 * ((z f3_0 ^ (1 : Nat)) * ((z f3_1 ^ (0 : Nat)) * ((z f3_2 ^ (1 : Nat)) * 1))) +
      (3 * ((z f3_0 ^ (0 : Nat)) * ((z f3_1 ^ (0 : Nat)) * ((z f3_2 ^ (0 : Nat)) * 1))) + 0))) = 0 at hAx3
  rw [int_pow_one_eq, int_pow_one_eq, int_pow_one_eq, int_pow_zero_eq, int_pow_zero_eq, int_pow_zero_eq] at hAx3
  cases int_sq_eq_one_iff hz0Sq with
  | inl hp0 =>
    cases int_sq_eq_one_iff hz1Sq with
    | inl hp1 =>
      cases int_sq_eq_one_iff hz2Sq with
      | inl hp2 => rw [hp0, hp1, hp2] at hAx3; omega
      | inr hm2 => rw [hp0, hp1, hm2] at hAx3; omega
    | inr hm1 =>
      cases int_sq_eq_one_iff hz2Sq with
      | inl hp2 => rw [hp0, hm1, hp2] at hAx3; omega
      | inr hm2 => rw [hp0, hm1, hm2] at hAx3; omega
  | inr hm0 =>
    cases int_sq_eq_one_iff hz1Sq with
    | inl hp1 =>
      cases int_sq_eq_one_iff hz2Sq with
      | inl hp2 => rw [hm0, hp1, hp2] at hAx3; omega
      | inr hm2 => rw [hm0, hp1, hm2] at hAx3; omega
    | inr hm1 =>
      cases int_sq_eq_one_iff hz2Sq with
      | inl hp2 => rw [hm0, hm1, hp2] at hAx3; omega
      | inr hm2 => rw [hm0, hm1, hm2] at hAx3; omega

private theorem exps3_eq_of_vals {e1 e2 : Exps 3}
    (h0 : e1 f3_0 = e2 f3_0) (h1 : e1 f3_1 = e2 f3_1) (h2 : e1 f3_2 = e2 f3_2) :
    e1 = e2 := by
  funext i
  match i with
  | ⟨0, hi⟩ =>
    have hc : (⟨0, hi⟩ : Fin 3) = f3_0 := Fin.ext rfl
    rw [hc]; exact h0
  | ⟨1, hi⟩ =>
    have hc : (⟨1, hi⟩ : Fin 3) = f3_1 := Fin.ext rfl
    rw [hc]; exact h1
  | ⟨2, hi⟩ =>
    have hc : (⟨2, hi⟩ : Fin 3) = f3_2 := Fin.ext rfl
    rw [hc]; exact h2
  | ⟨k + 3, hi⟩ => omega

private theorem exps3_deg0_eq_zero {e : Exps 3} (h : expsDeg e = 0) : e = zeroExps 3 := by
  change e f3_0 + (e f3_1 + (e f3_2 + 0)) = 0 at h
  have h0 : zeroExps 3 f3_0 = 0 := rfl
  have h1 : zeroExps 3 f3_1 = 0 := rfl
  have h2 : zeroExps 3 f3_2 = 0 := rfl
  exact exps3_eq_of_vals (by omega) (by omega) (by omega)

private theorem exps3_deg_le1_cases {e : Exps 3} (h : expsDeg e ≤ 1) :
    e = deg1Basis3 f4b_0 ∨ e = deg1Basis3 f4b_1 ∨ e = deg1Basis3 f4b_2 ∨ e = deg1Basis3 f4b_3 := by
  change e f3_0 + (e f3_1 + (e f3_2 + 0)) ≤ 1 at h
  have h0b0 : deg1Basis3 f4b_0 f3_0 = 0 := rfl
  have h0b1 : deg1Basis3 f4b_0 f3_1 = 0 := rfl
  have h0b2 : deg1Basis3 f4b_0 f3_2 = 0 := rfl
  have h1b0 : deg1Basis3 f4b_1 f3_0 = 1 := rfl
  have h1b1 : deg1Basis3 f4b_1 f3_1 = 0 := rfl
  have h1b2 : deg1Basis3 f4b_1 f3_2 = 0 := rfl
  have h2b0 : deg1Basis3 f4b_2 f3_0 = 0 := rfl
  have h2b1 : deg1Basis3 f4b_2 f3_1 = 1 := rfl
  have h2b2 : deg1Basis3 f4b_2 f3_2 = 0 := rfl
  have h3b0 : deg1Basis3 f4b_3 f3_0 = 0 := rfl
  have h3b1 : deg1Basis3 f4b_3 f3_1 = 0 := rfl
  have h3b2 : deg1Basis3 f4b_3 f3_2 = 1 := rfl
  cases hc0 : e f3_0 with
  | zero =>
    rw [hc0] at h
    cases hc1 : e f3_1 with
    | zero =>
      rw [hc1] at h
      cases hc2 : e f3_2 with
      | zero =>
        left
        exact exps3_eq_of_vals (Eq.trans hc0 h0b0.symm) (Eq.trans hc1 h0b1.symm) (Eq.trans hc2 h0b2.symm)
      | succ k2 =>
        rw [hc2] at h
        cases k2 with
        | zero =>
          right; right; right
          exact exps3_eq_of_vals (Eq.trans hc0 h3b0.symm) (Eq.trans hc1 h3b1.symm) (Eq.trans hc2 h3b2.symm)
        | succ _ => exact False.elim (by omega)
    | succ k1 =>
      rw [hc1] at h
      cases k1 with
      | zero =>
        have hz2 : e f3_2 = 0 := by omega
        right; right; left
        exact exps3_eq_of_vals (Eq.trans hc0 h2b0.symm) (Eq.trans hc1 h2b1.symm) (Eq.trans hz2 h2b2.symm)
      | succ _ => exact False.elim (by omega)
  | succ k0 =>
    rw [hc0] at h
    cases k0 with
    | zero =>
      have hz1 : e f3_1 = 0 := by omega
      have hz2 : e f3_2 = 0 := by omega
      right; left
      exact exps3_eq_of_vals (Eq.trans hc0 h1b0.symm) (Eq.trans hz1 h1b1.symm) (Eq.trans hz2 h1b2.symm)
    | succ _ => exact False.elim (by omega)

private theorem evalFunctional_mulTerm_scale {v : Nat} (μ : Exps v → Int)
    (e1 : Exps v) (c1 : Int) (Q : SoSPoly v) :
    evalFunctional μ (sosPolyMulTerm e1 c1 Q) =
      c1 * evalFunctional μ (sosPolyMulTerm e1 1 Q) := by
  induction Q with
  | nil =>
    unfold sosPolyMulTerm evalFunctional
    rw [Int.mul_zero]
  | cons t rest ih =>
    rcases t with ⟨e2, c2⟩
    unfold sosPolyMulTerm evalFunctional
    rw [ih, Int.one_mul, Int.mul_add, Int.mul_assoc]

private theorem addExps_comm {v : Nat} (e1 e2 : Exps v) : addExps e1 e2 = addExps e2 e1 := by
  funext i
  exact Nat.add_comm (e1 i) (e2 i)

private theorem evalFunctional_mulTerm_one_symm {v : Nat} (μ : Exps v → Int)
    (e1 : Exps v) (Q : SoSPoly v) :
    evalFunctional μ (sosPolyMulTerm e1 1 Q) =
      evalFunctional μ (sosPolyMul Q [(e1, 1)]) := by
  induction Q with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨e2, c2⟩
    dsimp only [sosPolyMulTerm, sosPolyMul, List.cons_append, List.nil_append, evalFunctional]
    rw [Int.one_mul, Int.mul_one, addExps_comm e1 e2, ih]

private theorem deg1_left_linear_expansion (μ : Exps 3 → Int) (Q : SoSPoly 3)
    (P : SoSPoly 3) : sosPolyDeg P ≤ 1 →
      evalFunctional μ (sosPolyMul P Q) =
        coeffAt P (deg1Basis3 f4b_0) * evalFunctional μ (sosPolyMulTerm (deg1Basis3 f4b_0) 1 Q) +
        coeffAt P (deg1Basis3 f4b_1) * evalFunctional μ (sosPolyMulTerm (deg1Basis3 f4b_1) 1 Q) +
        coeffAt P (deg1Basis3 f4b_2) * evalFunctional μ (sosPolyMulTerm (deg1Basis3 f4b_2) 1 Q) +
        coeffAt P (deg1Basis3 f4b_3) * evalFunctional μ (sosPolyMulTerm (deg1Basis3 f4b_3) 1 Q) := by
  induction P with
  | nil =>
    intro _
    dsimp only [sosPolyMul, evalFunctional, coeffAt]
    rw [Int.zero_mul, Int.zero_mul, Int.zero_mul, Int.zero_mul]
    rfl
  | cons hd ts ih =>
    rcases hd with ⟨e, c⟩
    intro hDeg
    dsimp only [sosPolyDeg] at hDeg
    have heDeg : expsDeg e ≤ 1 := Nat.le_trans (natMax_ge_left _ _) hDeg
    have htsDeg : sosPolyDeg ts ≤ 1 := Nat.le_trans (natMax_ge_right _ _) hDeg
    dsimp only [sosPolyMul]
    rw [evalFunctional_append, evalFunctional_mulTerm_scale, ih htsDeg]
    dsimp only [coeffAt]
    cases exps3_deg_le1_cases heDeg with
    | inl hb0 =>
      rw [hb0]
      have h00 : expsEq (deg1Basis3 f4b_0) (deg1Basis3 f4b_0) = true := rfl
      have h01 : expsEq (deg1Basis3 f4b_0) (deg1Basis3 f4b_1) = false := rfl
      have h02 : expsEq (deg1Basis3 f4b_0) (deg1Basis3 f4b_2) = false := rfl
      have h03 : expsEq (deg1Basis3 f4b_0) (deg1Basis3 f4b_3) = false := rfl
      rw [h00, h01, h02, h03]
      dsimp
      rw [Int.zero_add, Int.zero_add, Int.zero_add, Int.add_mul]
      omega
    | inr hRest1 =>
      cases hRest1 with
      | inl hb1 =>
        rw [hb1]
        have h10 : expsEq (deg1Basis3 f4b_1) (deg1Basis3 f4b_0) = false := rfl
        have h11 : expsEq (deg1Basis3 f4b_1) (deg1Basis3 f4b_1) = true := rfl
        have h12 : expsEq (deg1Basis3 f4b_1) (deg1Basis3 f4b_2) = false := rfl
        have h13 : expsEq (deg1Basis3 f4b_1) (deg1Basis3 f4b_3) = false := rfl
        rw [h10, h11, h12, h13]
        dsimp
        rw [Int.zero_add, Int.zero_add, Int.zero_add, Int.add_mul]
        omega
      | inr hRest2 =>
        cases hRest2 with
        | inl hb2 =>
          rw [hb2]
          have h20 : expsEq (deg1Basis3 f4b_2) (deg1Basis3 f4b_0) = false := rfl
          have h21 : expsEq (deg1Basis3 f4b_2) (deg1Basis3 f4b_1) = false := rfl
          have h22 : expsEq (deg1Basis3 f4b_2) (deg1Basis3 f4b_2) = true := rfl
          have h23 : expsEq (deg1Basis3 f4b_2) (deg1Basis3 f4b_3) = false := rfl
          rw [h20, h21, h22, h23]
          dsimp
          rw [Int.zero_add, Int.zero_add, Int.zero_add, Int.add_mul]
          omega
        | inr hb3 =>
          rw [hb3]
          have h30 : expsEq (deg1Basis3 f4b_3) (deg1Basis3 f4b_0) = false := rfl
          have h31 : expsEq (deg1Basis3 f4b_3) (deg1Basis3 f4b_1) = false := rfl
          have h32 : expsEq (deg1Basis3 f4b_3) (deg1Basis3 f4b_2) = false := rfl
          have h33 : expsEq (deg1Basis3 f4b_3) (deg1Basis3 f4b_3) = true := rfl
          rw [h30, h31, h32, h33]
          dsimp
          rw [Int.zero_add, Int.zero_add, Int.zero_add, Int.add_mul]
          omega

private theorem deg1_bilinear_eq_of_same_coeffs (μ : Exps 3 → Int)
    (P1 P2 Q1 Q2 : SoSPoly 3)
    (hP1 : sosPolyDeg P1 ≤ 1) (hP2 : sosPolyDeg P2 ≤ 1)
    (hQ1 : sosPolyDeg Q1 ≤ 1) (hQ2 : sosPolyDeg Q2 ≤ 1)
    (hcP : ∀ u : Fin 4, coeffAt P1 (deg1Basis3 u) = coeffAt P2 (deg1Basis3 u))
    (hcQ : ∀ u : Fin 4, coeffAt Q1 (deg1Basis3 u) = coeffAt Q2 (deg1Basis3 u)) :
    evalFunctional μ (sosPolyMul P1 Q1) = evalFunctional μ (sosPolyMul P2 Q2) := by
  have hRightEq : ∀ u : Fin 4,
      evalFunctional μ (sosPolyMulTerm (deg1Basis3 u) 1 Q1) =
        evalFunctional μ (sosPolyMulTerm (deg1Basis3 u) 1 Q2) := by
    intro u
    rw [evalFunctional_mulTerm_one_symm μ (deg1Basis3 u) Q1,
        evalFunctional_mulTerm_one_symm μ (deg1Basis3 u) Q2,
        deg1_left_linear_expansion μ [(deg1Basis3 u, 1)] Q1 hQ1,
        deg1_left_linear_expansion μ [(deg1Basis3 u, 1)] Q2 hQ2,
        hcQ f4b_0, hcQ f4b_1, hcQ f4b_2, hcQ f4b_3]
  rw [deg1_left_linear_expansion μ Q1 P1 hP1,
      deg1_left_linear_expansion μ Q2 P2 hP2,
      hcP f4b_0, hcP f4b_1, hcP f4b_2, hcP f4b_3,
      hRightEq f4b_0, hRightEq f4b_1, hRightEq f4b_2, hRightEq f4b_3]

private theorem basisPoly_deg1_spec (qCoeffs : Fin 4 → Int) :
    sosPolyDeg (basisPoly deg1Basis3 qCoeffs) ≤ 1 ∧
    ∀ u : Fin 4, coeffAt (basisPoly deg1Basis3 qCoeffs) (deg1Basis3 u) = qCoeffs u := by
  refine ⟨?_, ?_⟩
  · have hDegVal : sosPolyDeg (basisPoly deg1Basis3 qCoeffs) = 1 := rfl
    rw [hDegVal]
    exact Nat.le_refl 1
  · intro u
    match u with
    | ⟨0, hu⟩ =>
      have hc : (⟨0, hu⟩ : Fin 4) = f4b_0 := Fin.ext rfl
      rw [hc]
      change qCoeffs f4b_0 + (0 + (0 + (0 + 0))) = qCoeffs f4b_0
      omega
    | ⟨1, hu⟩ =>
      have hc : (⟨1, hu⟩ : Fin 4) = f4b_1 := Fin.ext rfl
      rw [hc]
      change 0 + (qCoeffs f4b_1 + (0 + (0 + 0))) = qCoeffs f4b_1
      omega
    | ⟨2, hu⟩ =>
      have hc : (⟨2, hu⟩ : Fin 4) = f4b_2 := Fin.ext rfl
      rw [hc]
      change 0 + (0 + (qCoeffs f4b_2 + (0 + 0))) = qCoeffs f4b_2
      omega
    | ⟨3, hu⟩ =>
      have hc : (⟨3, hu⟩ : Fin 4) = f4b_3 := Fin.ext rfl
      rw [hc]
      change 0 + (0 + (0 + (qCoeffs f4b_3 + 0))) = qCoeffs f4b_3
      omega
    | ⟨k + 4, hu⟩ => omega

private theorem addExps_zero_left {v : Nat} (e : Exps v) : addExps (zeroExps v) e = e := by
  funext i
  exact Nat.zero_add (e i)

private theorem evalFunctional_mulTerm_zeroExps {v : Nat} (μ : Exps v → Int)
    (c : Int) (f : SoSPoly v) :
    evalFunctional μ (sosPolyMulTerm (zeroExps v) c f) = c * evalFunctional μ f := by
  induction f with
  | nil =>
    unfold sosPolyMulTerm evalFunctional
    rw [Int.mul_zero]
  | cons t rest ih =>
    rcases t with ⟨e, cf⟩
    unfold sosPolyMulTerm evalFunctional
    rw [addExps_zero_left, ih, Int.mul_add, Int.mul_assoc]

private theorem deg0_mul_annihilates (μ : Exps 3 → Int) (f : SoSPoly 3)
    (hfZero : evalFunctional μ f = 0) :
    ∀ (m : SoSPoly 3), sosPolyDeg m = 0 → evalFunctional μ (sosPolyMul m f) = 0
  | [], _ => rfl
  | (e, c) :: ts, hDeg0 => by
    unfold sosPolyDeg at hDeg0
    have heLe0 : expsDeg e ≤ 0 := by
      have h1 := natMax_ge_left (expsDeg e) (sosPolyDeg ts)
      omega
    have htsLe0 : sosPolyDeg ts ≤ 0 := by
      have h2 := natMax_ge_right (expsDeg e) (sosPolyDeg ts)
      omega
    have he0 : expsDeg e = 0 := by omega
    have hts0 : sosPolyDeg ts = 0 := by omega
    unfold sosPolyMul
    rw [evalFunctional_append, exps3_deg0_eq_zero he0, evalFunctional_mulTerm_zeroExps,
        hfZero, Int.mul_zero, deg0_mul_annihilates μ f hfZero ts hts0]
    rfl

theorem parity_xor2_degree2_sos_and_negative_pivot_witness :
    (∀ z : Fin 3 → Int, ¬ (∀ f, InList f parityXor2Axioms → evalSoSPolyAt f z = 0)) ∧
    validGramLDLTBool parityXor2Moments deg1Basis3 2 parityXor2FactorL parityXor2PivotsD = true ∧
    (SoSRefutation 2 parityXor2Axioms → False) ∧
    validGramLDLTBool mutantNegPivotMoments deg1Basis3 3 parityXor2FactorL mutantNegPivotPivotsD = false ∧
    evalFunctional mutantNegPivotMoments
      (sosPolyMul [(varExp3 0 1, 1), (varExp3 1 1, 1), (varExp3 2 1, 1)]
                  [(varExp3 0 1, 1), (varExp3 1 1, 1), (varExp3 2 1, 1)]) = -3 := by
  have hBoolGram :
      validGramLDLTBool parityXor2Moments deg1Basis3 2 parityXor2FactorL parityXor2PivotsD = true :=
    rfl
  refine ⟨parityXor2_unsatisfiable_int, hBoolGram, ?_, rfl, rfl⟩
  have hGram := validGramLDLT_of_bool hBoolGram
  apply pseudoExpect_sos_refutation_impossible 2 parityXor2Axioms parityXor2Moments
  · have hOne : evalFunctional parityXor2Moments [(zeroExps 3, 1)] = 2 := rfl
    rw [hOne]
    omega
  · intro q hqDeg2
    have hqDeg1 : sosPolyDeg q ≤ 1 := by omega
    let qCoeffs : Fin 4 → Int := fun u => coeffAt q (deg1Basis3 u)
    let qB : SoSPoly 3 := basisPoly deg1Basis3 qCoeffs
    rcases basisPoly_deg1_spec qCoeffs with ⟨hqBDeg1, hqBCoeffs⟩
    have hEqEval : evalFunctional parityXor2Moments (sosPolyMul q q) =
        evalFunctional parityXor2Moments (sosPolyMul qB qB) :=
      deg1_bilinear_eq_of_same_coeffs parityXor2Moments q qB q qB hqDeg1 hqBDeg1 hqDeg1 hqBDeg1
        (fun u => (hqBCoeffs u).symm) (fun u => (hqBCoeffs u).symm)
    rw [hEqEval]
    exact gram_ldlt_certifies_sos_square_nonneg parityXor2Moments deg1Basis3 2
      parityXor2FactorL parityXor2PivotsD hGram qCoeffs
  · intro m f hfIn hDegSum
    cases hfIn with
    | inl hf0 =>
      subst hf0
      have hfDeg : sosPolyDeg [(varExp3 0 2, (1 : Int)), (zeroExps 3, -1)] = 2 := rfl
      rw [hfDeg] at hDegSum
      have hmDeg0 : sosPolyDeg m = 0 := by omega
      exact deg0_mul_annihilates parityXor2Moments _ rfl m hmDeg0
    | inr hRest1 =>
      cases hRest1 with
      | inl hf1 =>
        subst hf1
        have hfDeg : sosPolyDeg [(varExp3 1 2, (1 : Int)), (zeroExps 3, -1)] = 2 := rfl
        rw [hfDeg] at hDegSum
        have hmDeg0 : sosPolyDeg m = 0 := by omega
        exact deg0_mul_annihilates parityXor2Moments _ rfl m hmDeg0
      | inr hRest2 =>
        cases hRest2 with
        | inl hf2 =>
          subst hf2
          have hfDeg : sosPolyDeg [(varExp3 2 2, (1 : Int)), (zeroExps 3, -1)] = 2 := rfl
          rw [hfDeg] at hDegSum
          have hmDeg0 : sosPolyDeg m = 0 := by omega
          exact deg0_mul_annihilates parityXor2Moments _ rfl m hmDeg0
        | inr hRest3 =>
          cases hRest3 with
          | inl hf3 =>
            subst hf3
            have hfDeg :
                sosPolyDeg [(pairExp3 0 1, (2 : Int)), (pairExp3 1 2, 2),
                            (pairExp3 0 2, 2), (zeroExps 3, 3)] = 2 := rfl
            rw [hfDeg] at hDegSum
            have hmDeg0 : sosPolyDeg m = 0 := by omega
            exact deg0_mul_annihilates parityXor2Moments _ rfl m hmDeg0
          | inr hNil => exact False.elim hNil

end QueryLiftingWilliamsAndSoS



