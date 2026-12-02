/- Item 1. Interactive oracle proofs: syntax, completeness, round-by-round knowledge
soundness, after Chiesa and Yogev, "Building Cryptographic Proofs from Hash
Functions" (Section 23.1, Remark 25.1.2, Definitions 23.1.1, 31.1.1, 31.1.6).
Statements and data structures only. Lean reserves the letters Σ and Π, so the
alphabets Σᵢ are written `Sig i` and the proof strings Πᵢ are written `Pi`. -/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.BitVec

open Classical
open scoped ENNReal

noncomputable section

namespace Foundations

-- %<pr
/-- `Pr p`: the probability of `p t` for a uniformly random `t` in the finite set
`T`. -/
def Pr {T : Type} [Fintype T] (p : T → Prop) : ℝ≥0∞ :=
  ((Finset.univ.filter p).card : ℝ≥0∞) / (Fintype.card T : ℝ≥0∞)
-- %>

-- %<leanisadecl
/- Declared here; defined in leanVM: `Isa/Statement/LeanIsa.lean`,
   `Zkvm/Statement/Limits.lean`. -/
axiom LeanIsaProgram : Type
axiom PublicInput : Type
axiom Execution : LeanIsaProgram → Type
axiom ValidExecution (program : LeanIsaProgram) (input : PublicInput)
    (execution : Execution program) : Prop
axiom WithinLimits {program : LeanIsaProgram} (execution : Execution program) : Prop
axiom Execution.committedSize {program : LeanIsaProgram}
    (execution : Execution program) : ℕ
-- %>

-- %<relation
/-- Instances: a LeanISA program and a public input. -/
abbrev X : Type := LeanIsaProgram × PublicInput

/-- Witnesses of the instance `x`: the executions of its program. -/
abbrev W (x : X) : Type := Execution x.1

/-- The relation: `ℛ x e` reads `(x, e) ∈ ℛ`. The execution is valid, its memory has
at most 2^30 words, and its committed size is at most 2^30. -/
def ℛ (x : X) (e : W x) : Prop :=
  ValidExecution x.1 x.2 e ∧ WithinLimits e ∧ e.committedSize ≤ 2 ^ 30
-- %>

-- %<params
/-- The format of a `k`-round public-coin IOP: what its parameters determine. -/
structure Format where
  k   : ℕ                  -- round complexity
  A   : Fin k → Type       -- non-oracle messages  αᵢ ∈ Aᵢ
  Sig : Fin k → Type       -- alphabets            Σᵢ
  l   : Fin k → ℕ          -- proof lengths        Πᵢ ∈ Σᵢ^{lᵢ}
  R   : Fin k → Type       -- verifier messages    ρᵢ ∈ Rᵢ
  [finR : ∀ i, Fintype (R i)]      -- Rᵢ is finite
  [inhR : ∀ i, Inhabited (R i)]    -- and not empty
-- %>

attribute [instance] Format.finR Format.inhR

namespace Format
variable (S : Format)

-- %<msgs
/-- A proof string of round `i`: an element of `Σᵢ^{lᵢ}`. -/
abbrev Str (i : Fin S.k) : Type := Fin (S.l i) → S.Sig i
/-- The prover's message of round `i`: `(αᵢ, Πᵢ)`. -/
abbrev PMsg (i : Fin S.k) : Type := S.A i × S.Str i
-- %>

end Format

instance (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2 ^ n)) ⟨BitVec.ofFin, BitVec.toFin, fun _ => rfl, fun _ => rfl⟩

variable {S : Format}

-- %<prover
/-- A prover: its message of round `i` from the verifier's messages of the rounds
before. -/
abbrev Prover (S : Format) : Type :=
  (i : Fin S.k) → ((j : Fin S.k) → j < i → S.R j) → S.PMsg i

/-- The prover's messages in the interaction with verifier messages `ρ`. -/
def Prover.run (P : Prover S) (ρ : ∀ i, S.R i) : ∀ i, S.PMsg i :=
  fun i => P i (fun j _ => ρ j)
-- %>

-- %<verifier
/-- A public-coin verifier: its query sets, and its decision on the answers. -/
structure Verifier (S : Format) where
  Q   : (α : ∀ i, S.A i) → (ρ : ∀ i, S.R i) → (i : Fin S.k) → Finset (Fin (S.l i))
  dec : (α : ∀ i, S.A i) → (ρ : ∀ i, S.R i) →
          (ans : ∀ i, {j // j ∈ Q α ρ i} → S.Sig i) → Bool

/-- `V`: the decision on prover messages `m` and verifier messages `ρ`. -/
def Verifier.accepts (V : Verifier S) (m : ∀ i, S.PMsg i) (ρ : ∀ i, S.R i) :
    Prop :=
  V.dec (fun i => (m i).1) ρ (fun i j => (m i).2 j.1) = true
-- %>

-- %<iop
/-- A public-coin interactive oracle proof for the relation `ℛ`: the honest prover
takes a witness in `W x`, and completeness and soundness below are stated for `ℛ`.
Its parameters are the elements of `Par x`; they are data, sent first, and `fmt`
reads the format off them. -/
structure IOP where
  Par : X → Type                   -- parameters θ of x, chosen by the prover
  fmt : (x : X) → Par x → Format   -- the format that θ determines
  P   : (x : X) → W x → (θ : Par x) × Prover (fmt x θ)   -- honest prover
  V   : (x : X) → (θ : Par x) → Verifier (fmt x θ)        -- verifier
-- %>

-- %<complete
/-- Perfect completeness: on every `(x, w) ∈ ℛ` the honest prover is accepted with
probability one over the verifier's messages. -/
def IOP.PerfectlyComplete (I : IOP) : Prop :=
  ∀ (x : X) (w : W x), ℛ x w →
    Pr (fun ρ : ∀ i, (I.fmt x (I.P x w).1).R i =>
      (I.V x (I.P x w).1).accepts ((I.P x w).2.run ρ) ρ) = 1
-- %>

-- %<transcript
/-- One message of a transcript. -/
inductive Step (S : Format) : Type
  | prover   (i : Fin S.k) (m : S.PMsg i)
  | verifier (i : Fin S.k) (ρ : S.R i)

/-- A transcript, possibly partial. -/
abbrev Transcript (S : Format) : Type := List (Step S)

/-- `tr m ρ n n'`: the transcript with the first `n` prover messages of `m` and the
first `n'` verifier messages of `ρ`, in the order of the interaction. With `n' = n`
it ends with a verifier message, with `n = n' + 1` with a prover message. -/
def tr (m : ∀ i, S.PMsg i) (ρ : ∀ i, S.R i) (n n' : ℕ) : Transcript S :=
  (List.finRange S.k).flatMap fun i =>
    (if i.val < n then [Step.prover i (m i)] else []) ++
    (if i.val < n' then [Step.verifier i (ρ i)] else [])
-- %>

-- %<state
/-- A state function for `I` (state `false` is the state 0 of the book:
"doomed"). -/
structure IOP.IsStateFunction (I : IOP)
    (State : (x : X) → (θ : I.Par x) → Transcript (I.fmt x θ) → Bool) : Prop where
  /-- Empty transcript. -/
  empty : ∀ x θ, State x θ [] = false
  /-- Prover moves: a prover message does not leave state 0. -/
  prover : ∀ x θ (m : ∀ i, (I.fmt x θ).PMsg i) (ρ : ∀ i, (I.fmt x θ).R i) (n : ℕ),
    n < (I.fmt x θ).k →
    State x θ (tr m ρ n n) = false → State x θ (tr m ρ (n + 1) n) = false
  /-- Full transcript: in state 0 the verifier rejects. -/
  full : ∀ x θ (m : ∀ i, (I.fmt x θ).PMsg i) (ρ : ∀ i, (I.fmt x θ).R i),
    State x θ (tr m ρ (I.fmt x θ).k (I.fmt x θ).k) = false → ¬ (I.V x θ).accepts m ρ
-- %>

-- %<rbr
/-- A family of round errors: one error for every instance, parameters and round. -/
abbrev IOP.RoundErrors (I : IOP) : Type :=
  (x : X) → (θ : I.Par x) → Fin (I.fmt x θ).k → ℝ≥0∞

/-- Round-by-round knowledge errors `ε`, with extractor `E` and state function
`State`. In round `i`, after a prefix `(m₁, ρ₁, …, mᵢ)` in state 0, the verifier's
message `ρᵢ` is drawn, and the malicious prover `P̃` chooses its later messages from
`ρᵢ`. -/
def IOP.RbrKnowledgeSoundWith (I : IOP) (ε : I.RoundErrors)
    (E : (x : X) → (θ : I.Par x) → (∀ i, (I.fmt x θ).PMsg i) → Option (W x))
    (State : (x : X) → (θ : I.Par x) → Transcript (I.fmt x θ) → Bool) : Prop :=
  I.IsStateFunction State ∧
  ∀ (x : X) (θ : I.Par x) (i : Fin (I.fmt x θ).k)
    (m : ∀ j, (I.fmt x θ).PMsg j) (ρ : ∀ j, (I.fmt x θ).R j)
    (P' : (I.fmt x θ).R i → ∀ j, (I.fmt x θ).PMsg j),
    State x θ (tr m ρ (i.val + 1) i.val) = false →
    Pr (fun ρᵢ : (I.fmt x θ).R i =>
        (¬ ∃ w, E x θ (fun j => if j ≤ i then m j else P' ρᵢ j) = some w ∧ ℛ x w) ∧
        State x θ (tr m (Function.update ρ i ρᵢ) (i.val + 1) (i.val + 1)) = true)
      ≤ ε x θ i

/-- Round-by-round knowledge errors `ε`. -/
def IOP.RbrKnowledgeSound (I : IOP) (ε : I.RoundErrors) : Prop :=
  ∃ E State, I.RbrKnowledgeSoundWith ε E State

/-- Round-by-round knowledge soundness error `ε`: every round's error is at most
`ε`. -/
def IOP.RbrKnowledgeSoundError (I : IOP) (ε : ℝ≥0∞) : Prop :=
  I.RbrKnowledgeSound (fun _ _ _ => ε)
-- %>

/-! # Part 2. Non-interactive arguments in an oracle model
    (Chiesa–Yogev, Section 7.1: Definitions 7.1.1, 7.1.2, 7.1.5) -/

-- %<oracledist
/-- An oracle distribution `D`: the uniform distribution on a finite set `F` of
oracles. An oracle `f : F` answers a query `q : Q` with `eval f q : A`. -/
structure OracleDist where
  F : Type
  Q : Type
  A : Type
  eval : F → Q → A
  [finF : Fintype F]
-- %>

attribute [instance] OracleDist.finF

-- %<oraclecomp
/-- A deterministic algorithm with query access to an oracle, returning a value in
`α`. -/
inductive OracleComp (D : OracleDist) (α : Type) : Type
  | ret   (a : α)
  | query (q : D.Q) (k : D.A → OracleComp D α)

/-- A query-answer trace. -/
abbrev Trace (D : OracleDist) : Type := List (D.Q × D.A)

/-- Run with the oracle `f`: the output and the query-answer trace, `out ←(tr)
𝒜^f`. -/
def OracleComp.run {D : OracleDist} {α : Type} (f : D.F) :
    OracleComp D α → α × Trace D
  | .ret a     => (a, [])
  | .query q k => let r := (k (D.eval f q)).run f; (r.1, (q, D.eval f q) :: r.2)

/-- The output alone, `𝒜^f`. -/
def OracleComp.out {D : OracleDist} {α : Type} (f : D.F) (c : OracleComp D α) : α :=
  (c.run f).1

/-- `t`-query: at most `t` queries, whatever the answers. -/
def OracleComp.QueryBound {D : OracleDist} {α : Type} : OracleComp D α → ℕ → Prop
  | .ret _,     _ => True
  | .query _ k, t => 0 < t ∧ ∀ a, (k a).QueryBound (t - 1)
-- %>

/-- Sequencing of oracle algorithms. -/
def OracleComp.bind {D : OracleDist} {α β : Type} :
    OracleComp D α → (α → OracleComp D β) → OracleComp D β
  | .ret a,     g => g a
  | .query q k, g => .query q (fun r => (k r).bind g)

instance {D : OracleDist} : Monad (OracleComp D) where
  pure := .ret
  bind := .bind

-- %<narg
/-- A non-interactive argument for the relation `ℛ`, with oracle distribution `D`.
As in an IOP, the prover chooses parameters `θ : Par x`; they come with the proof. -/
structure NARG (D : OracleDist) where
  Par   : X → Type                        -- parameters θ of x, chosen by the prover
  Proof : (x : X) → Par x → Type          -- proofs (argument strings) π for x and θ
  -- the prover outputs parameters and a proof, or fails
  P : (x : X) → W x → OracleComp D (Option ((θ : Par x) × Proof x θ))
  -- the verifier
  V : (x : X) → (θ : Par x) → Proof x θ → OracleComp D Bool
-- %>

variable {D : OracleDist}

-- %<nargcomplete
/-- A completeness adversary: with query access to the oracle it chooses an instance
and a witness. -/
abbrev CompletenessAdversary (D : OracleDist) : Type := OracleComp D ((x : X) × W x)

/-- The completeness experiment: the adversary's choice `(x, w)`, then the honest
prover on it and the verifier's verdict on its proof, all with the same oracle. No
proof counts as a rejection. -/
def NARG.completenessExperiment (N : NARG D) (A : CompletenessAdversary D) :
    OracleComp D (((x : X) × W x) × Bool) := do
  let c ← A
  match ← N.P c.1 c.2 with
  | none   => return (c, false)
  | some p => return (c, ← N.V c.1 p.1 p.2)

/-- Completeness error `δ`: `δ t` bounds the probability that a `t`-query adversary
chooses a pair in `ℛ` on which the honest prover's proof is rejected, or missing. -/
def NARG.Complete (N : NARG D) (δ : ℕ → ℝ≥0∞) : Prop :=
  ∀ (t : ℕ) (A : CompletenessAdversary D), A.QueryBound t →
    Pr (fun f : D.F =>
        let x := ((N.completenessExperiment A).out f).1.1
        let w := ((N.completenessExperiment A).out f).1.2
        let b := ((N.completenessExperiment A).out f).2
        ℛ x w ∧ b = false)
      ≤ δ t

/-- Perfect completeness. -/
def NARG.PerfectlyComplete (N : NARG D) : Prop := N.Complete (fun _ => 0)
-- %>

-- %<nargks
/-- A straight-line extractor: from the instance, the parameters, the proof, the
prover's query-answer trace `tr` and the verifier's `trV`, a witness or nothing. -/
abbrev NARG.Extractor (N : NARG D) : Type :=
  (x : X) → (θ : N.Par x) → N.Proof x θ → (tr : Trace D) → (trV : Trace D) →
    Option (W x)

/-- Straight-line knowledge soundness error `κ`, with the extractor `E`:
`κ t` bounds the probability that a `t`-query prover `P'` outputs an instance,
parameters and a proof that the verifier accepts while `E` returns no witness. -/
def NARG.KnowledgeSoundWith (N : NARG D) (κ : ℕ → ℝ≥0∞)
    (E : N.Extractor) : Prop :=
  ∀ (t : ℕ) (P' : OracleComp D ((x : X) × (θ : N.Par x) × N.Proof x θ)),
    P'.QueryBound t →
    Pr (fun f : D.F =>
        let x  := (P'.run f).1.1
        let θ  := (P'.run f).1.2.1
        let π  := (P'.run f).1.2.2
        let tr := (P'.run f).2
        let b   := ((N.V x θ π).run f).1
        let trV := ((N.V x θ π).run f).2
        b = true ∧ ¬ ∃ w, E x θ π tr trV = some w ∧ ℛ x w)
      ≤ κ t

/-- Straight-line knowledge soundness error `κ`. -/
def NARG.KnowledgeSound (N : NARG D) (κ : ℕ → ℝ≥0∞) : Prop :=
  ∃ E, N.KnowledgeSoundWith κ E

/-- The extractor does not read the verifier's trace. -/
def NARG.Extractor.ProverTraceOnly {N : NARG D} (E : N.Extractor) : Prop :=
  ∀ x θ π tr trV trV', E x θ π tr trV = E x θ π tr trV'
-- %>

-- %<extractorprogram
/-- A machine model for extractors: its programs, and the output of a program on an
input if the program has size at most `size` and halts within `budget` steps. -/
structure Machine where
  Program : Type
  Input   : Type
  Output  : Type
  outputWithin : Program → (size budget : ℕ) → Input → Option Output

/-- An extractor as a program of the machine `M`: the program, a bound on its
size, a budget of steps (the extraction time) that may depend on the proof and on
the number of queries in the prover's trace, and the encoding of its input and
output. -/
structure NARG.ExtractorProgram (N : NARG D) (M : Machine) where
  program : M.Program
  size    : ℕ
  et      : (x : X) → (θ : N.Par x) → N.Proof x θ → (queries : ℕ) → ℕ
  encode  : (x : X) → (θ : N.Par x) → N.Proof x θ → (tr : Trace D) → (trV : Trace D) →
              M.Input
  decode  : (x : X) → M.Output → Option (W x)

/-- The extractor that the program computes. It returns nothing if the program is
larger than `size` or does not halt within its extraction time. -/
def NARG.ExtractorProgram.extractor {N : NARG D} {M : Machine}
    (E : N.ExtractorProgram M) : N.Extractor :=
  fun x θ π tr trV =>
    (M.outputWithin E.program E.size (E.et x θ π tr.length)
      (E.encode x θ π tr trV)).bind (E.decode x)

/-- Straight-line knowledge soundness error `κ` with extraction by the program
`E`. -/
def NARG.KnowledgeSoundProgram (N : NARG D) (κ : ℕ → ℝ≥0∞) {M : Machine}
    (E : N.ExtractorProgram M) : Prop :=
  N.KnowledgeSoundWith κ E.extractor
-- %>

-- %<rpm
/-- A state of Keccak-f[1600]. -/
abbrev KeccakState : Type := BitVec 1600

/-- LeanVM's oracle distribution: one uniformly random permutation of the states,
queried forwards (`Sum.inl`) and backwards (`Sum.inr`). -/
def RPM : OracleDist where
  F := Equiv.Perm KeccakState
  Q := KeccakState ⊕ KeccakState
  A := KeccakState
  eval p q := match q with
    | .inl s => p s
    | .inr s => p.symm s
-- %>


/-! # Part 3. Compilers, and the BCS transformation with a duplex sponge
    (Chiesa–Yogev, Construction 25.1.1 and Remark 25.1.2; Chiesa–Orrù, ePrint 2025/536) -/

-- %<compiler
/-- A compiler: it maps an interactive oracle proof to a non-interactive argument
with oracle distribution `D`, both for the relation `ℛ`. -/
abbrev Compiler (D : OracleDist) : Type 1 := IOP → NARG D

/-- `C` preserves completeness on `I` up to `δ`: if `I` is perfectly complete, then
the argument `C I` has completeness error `δ`. -/
def Compiler.PreservesCompleteness (C : Compiler D) (I : IOP) (δ : ℕ → ℝ≥0∞) : Prop :=
  I.PerfectlyComplete → (C I).Complete δ

/-- `C` preserves knowledge soundness on `I` up to `Γ`: if `I` has round-by-round
knowledge errors `ε`, then the argument `C I` has straight-line knowledge soundness
error `t ↦ Γ ε t`. -/
def Compiler.PreservesKnowledgeSoundness (C : Compiler D) (I : IOP)
    (Γ : I.RoundErrors → ℕ → ℝ≥0∞) : Prop :=
  ∀ ε, I.RbrKnowledgeSound ε → (C I).KnowledgeSound (Γ ε)
-- %>

-- %<merkle
/-- A Merkle commitment scheme `MT = (Commit, Open, Check)` over the oracles of `D`,
for strings in `Sig^l`, one leaf per symbol (Chiesa–Yogev, Chapter 18). -/
structure MerkleScheme (D : OracleDist) where
  Root : Type                                  -- commitments rt
  Td   : Type                                  -- opening trapdoors td
  Pf   : Type                                  -- opening proofs pf
  Commit : {Sig : Type} → {l : ℕ} → (Fin l → Sig) → OracleComp D (Root × Td)
  Open   : {l : ℕ} → Td → Finset (Fin l) → OracleComp D Pf
  Check  : {Sig : Type} → {l : ℕ} →
             Root → Finset (Fin l) → (Fin l → Option Sig) → Pf → OracleComp D Bool
  [inhRoot : Inhabited Root] [inhTd : Inhabited Td] [inhPf : Inhabited Pf]
-- %>

attribute [instance] MerkleScheme.inhRoot MerkleScheme.inhTd MerkleScheme.inhPf

-- %<sponge
/-- A duplex sponge `DS = (Start, Absorb, Squeeze)` over the oracles of `D`, with
units (the permutation's alphabet) `U` and sponge states `St` (Chiesa–Orrù,
Construction 3.3). -/
structure DuplexSponge (D : OracleDist) where
  U  : Type
  St : Type
  Start   : List U → OracleComp D St
  Absorb  : St → List U → OracleComp D St
  Squeeze : St → ℕ → OracleComp D (List U × St)
-- %>

-- %<codec
/-- A codec for the format `S`: `φ i` encodes the prover's absorbed message of
round `i` (non-oracle message, nonce, Merkle root), `len i` is the number of units
squeezed, and `ψ i` decodes them into the verifier's message `ρᵢ` and the
proof-of-work string `uᵢ`. -/
structure Codec (S : Format) (MT : MerkleScheme D) (DS : DuplexSponge D) where
  φ   : (i : Fin S.k) → S.A i → ℕ → MT.Root → List DS.U
  len : Fin S.k → ℕ
  ψ   : (i : Fin S.k) → List DS.U → S.R i × BitVec 64
-- %>

-- %<pow
/-- The proof-of-work test: the low `b` bits of `u` are zero. -/
def pow (b : ℕ) (u : BitVec 64) : Prop := u.toNat % 2 ^ b = 0
-- %>

variable {MT : MerkleScheme D} {DS : DuplexSponge D}

-- %<bcsarg
/-- The proof without the parameters: `(αᵢ, ηᵢ, rtᵢ, aᵢ, pfᵢ)` for every
round `i`. The answers `aᵢ = Πᵢ[Qᵢ]` are a partial string. -/
structure BCS.Body (S : Format) (MT : MerkleScheme D) where
  α   : ∀ i, S.A i
  η   : Fin S.k → ℕ
  rt  : Fin S.k → MT.Root
  ans : ∀ i, Fin (S.l i) → Option (S.Sig i)
  pf  : Fin S.k → MT.Pf
-- %>

-- %<bcsderive
/-- Step 2(c): the verifier's message `ρᵢ` and the proof-of-work string `uᵢ` of round
`i`, from the sponge state after round `i - 1`, the non-oracle message, the nonce and
the root. -/
def BCS.derive (cdc : Codec S MT DS) (st : DS.St) (i : Fin S.k) (α : S.A i) (η : ℕ)
    (rt : MT.Root) : OracleComp D ((S.R i × BitVec 64) × DS.St) := do
  let st' ← DS.Absorb st (cdc.φ i α η rt)
  let out ← DS.Squeeze st' (cdc.len i)
  return (cdc.ψ i out.1, out.2)
-- %>

-- %<bcsverify
/-- The IOP verifier's decision when its queries are answered from partial
strings. -/
def Verifier.acceptsAnswers (V : Verifier S) (α : ∀ i, S.A i) (ρ : ∀ i, S.R i)
    (ans : ∀ i, Fin (S.l i) → Option (S.Sig i)) : Prop :=
  ∃ h : ∀ i j, j ∈ V.Q α ρ i → (ans i j).isSome = true,
    V.dec α ρ (fun i j => (ans i j.1).get (h i j.1 j.2)) = true

/-- Verifier, step 1: all verifier messages, derived from the proof, and whether
every proof-of-work string passes the test of its round, for the schedule `b`. -/
def BCS.challenges (cdc : Codec S MT DS) (b : Fin S.k → ℕ) (st₀ : DS.St)
    (π : BCS.Body S MT) : OracleComp D ((∀ i, S.R i) × Bool) := do
  let r ← (List.finRange S.k).foldlM
    (fun (s : DS.St × (∀ j, S.R j) × Bool) i => do
      let d ← BCS.derive cdc s.1 i (π.α i) (π.η i) (π.rt i)
      return (d.2, Function.update s.2.1 i d.1.1, s.2.2 && decide (pow (b i) d.1.2)))
    (st₀, fun _ => default, true)
  return r.2

/-- Verifier, steps 1 to 3. -/
def BCS.verifyBody (V : Verifier S) (cdc : Codec S MT DS) (b : Fin S.k → ℕ)
    (st₀ : DS.St) (π : BCS.Body S MT) : OracleComp D Bool := do
  let r ← BCS.challenges cdc b st₀ π                            -- 1: (ρ, tests pass)
  let okMT ← (List.finRange S.k).allM fun i =>                  -- 3
    MT.Check (π.rt i) (V.Q π.α r.1 i) (π.ans i) (π.pf i)
  return r.2 && decide (V.acceptsAnswers π.α r.1 π.ans) && okMT  -- 2
-- %>

-- %<bcsprove
/-- The prover's state between rounds. -/
structure BCS.ProverState (S : Format) (MT : MerkleScheme D) (DS : DuplexSponge D)
    where
  st : DS.St
  ρ  : ∀ j, S.R j
  η  : Fin S.k → ℕ
  rt : Fin S.k → MT.Root
  td : Fin S.k → MT.Td

/-- The nonce search of step 2(c): try `η, η + 1, …`, at most `T` nonces, until the
derived proof-of-work string passes the test with `b` bits. With `b = 0` the first
nonce passes. -/
def BCS.search (cdc : Codec S MT DS) (b : ℕ) (st : DS.St) (i : Fin S.k) (α : S.A i)
    (rt : MT.Root) : (T : ℕ) → (η : ℕ) → OracleComp D (Option (ℕ × S.R i × DS.St))
  | 0,     _ => return none
  | T + 1, η => do
    let d ← BCS.derive cdc st i α η rt
    if pow b d.1.2 then return some (η, d.1.1, d.2)
    else BCS.search cdc b st i α rt T (η + 1)

/-- Prover, steps 2 to 5, for the IOP prover `P` and the schedule `b`. -/
def BCS.proveBody (P : Prover S) (V : Verifier S) (cdc : Codec S MT DS)
    (b : Fin S.k → ℕ) (T : ℕ) (st₀ : DS.St) : OracleComp D (Option (BCS.Body S MT)) := do
  let init : Option (BCS.ProverState S MT DS) :=
    some ⟨st₀, fun _ => default, fun _ => 0, fun _ => default, fun _ => default⟩
  let fin ← (List.finRange S.k).foldlM                          -- 2
    (fun (s? : Option (BCS.ProverState S MT DS)) i =>
      match s? with
      | none => return none
      | some s => do
        let m := P i (fun j _ => s.ρ j)                         -- 2(a): (αᵢ, Πᵢ)
        let c ← MT.Commit m.2                                   -- 2(b): (rtᵢ, tdᵢ)
        let r ← BCS.search cdc (b i) s.st i m.1 c.1 T 0         -- 2(c)
        match r with
        | none => return none
        | some (η, ρᵢ, st') =>
          return some ⟨st', Function.update s.ρ i ρᵢ, Function.update s.η i η,
            Function.update s.rt i c.1, Function.update s.td i c.2⟩)
    init
  match fin with
  | none => return none
  | some s => do
    let m := P.run s.ρ
    let Q := V.Q (fun i => (m i).1) s.ρ                         -- 3
    let pf ← (List.finRange S.k).foldlM                         -- 4
      (fun (acc : Fin S.k → MT.Pf) i => do
        let p ← MT.Open (s.td i) (Q i)
        return Function.update acc i p)
      (fun _ => default)
    return some ⟨fun i => (m i).1, s.η, s.rt,                   -- 5
      fun i j => if j ∈ Q i then some ((m i).2 j) else none, pf⟩
-- %>

-- %<bcs
/-- The ingredients of the transformation for the proof `I`. -/
structure BCS.Ingredients (I : IOP) (D : OracleDist) where
  MT  : MerkleScheme D
  DS  : DuplexSponge D
  φ₀  : (x : X) → I.Par x → List DS.U                -- encodes x and θ
  cdc : (x : X) → (θ : I.Par x) → Codec (I.fmt x θ) MT DS
  b   : (x : X) → (θ : I.Par x) → Fin (I.fmt x θ).k → ℕ   -- grinding schedule: bits bᵢ
  T   : ℕ                                            -- nonces tried per round

/-- The BCS transformation with a duplex sponge and grinding: from an IOP to a
non-interactive argument with the same parameters. -/
def BCS (I : IOP) (g : BCS.Ingredients I D) : NARG D where
  Par := I.Par
  Proof x θ := BCS.Body (I.fmt x θ) g.MT
  P x w := do
    let st₀ ← g.DS.Start (g.φ₀ x (I.P x w).1)                   -- 1
    let body ← BCS.proveBody (I.P x w).2 (I.V x (I.P x w).1)
      (g.cdc x (I.P x w).1) (g.b x (I.P x w).1) g.T st₀
    return body.map fun b => ⟨(I.P x w).1, b⟩
  V x θ π := do
    let st₀ ← g.DS.Start (g.φ₀ x θ)
    BCS.verifyBody (I.V x θ) (g.cdc x θ) (g.b x θ) st₀ π

/-- The transformation as a compiler, with ingredients given for every proof. -/
def BCS.compiler (g : (I : IOP) → BCS.Ingredients I D) : Compiler D :=
  fun I => BCS I (g I)
-- %>


/-! ## The two theorems of the transformation, as statements -/

-- %<bcscontracts
/- Properties of the ingredients that the theorems assume. They are declared and
not unfolded: this file defines neither a concrete Merkle scheme nor a concrete
sponge. -/

/-- `MT.Check` accepts every opening that `MT.Open` produces for a string committed
by `MT.Commit`. -/
axiom MerkleScheme.Complete (MT : MerkleScheme D) : Prop

/-- `MT` has multi-extraction error `κMT t` against `t`-query adversaries
(Chiesa–Yogev, Lemma 18.5.10). -/
axiom MerkleScheme.MultiExtractable (MT : MerkleScheme D) (κMT : ℕ → ℝ≥0∞) : Prop

/-- Against `t`-query adversaries, the verifier messages that `DS` derives are `εDS
t`-close to those of random oracles applied to the whole prefix, with a translation
of query-answer traces (Chiesa–Orrù, Lemma 5.1). -/
axiom DuplexSponge.Ideal (DS : DuplexSponge D) (εDS : ℕ → ℝ≥0∞) : Prop

/-- After a `t`-query adversary has chosen the instance and the witness, the verifier
messages derived in the honest run, for every nonce tried, are those of a uniformly
random function of the absorbed strings, except with total probability `εc t`. -/
axiom BCS.Ingredients.HonestUniform {I : IOP} (g : BCS.Ingredients I D)
    (εc : ℕ → ℝ≥0∞) : Prop
-- %>

-- %<bcscomplete
/-- Theorem 3.4, completeness. With a schedule that grinds in at most `G` rounds, by
at most `B` bits each, the transformation preserves completeness on `I` up to
`(t + G)·(1 - 2^-B)^T + εc t`. -/
def BCS.CompletenessStatement (g : (I : IOP) → BCS.Ingredients I D) (I : IOP)
    (G B : ℕ) (εc : ℕ → ℝ≥0∞) : Prop :=
  (∀ x θ, (Finset.univ.filter fun i => 0 < (g I).b x θ i).card ≤ G) →
  (∀ x θ i, (g I).b x θ i ≤ B) →
  (g I).MT.Complete → (g I).HonestUniform εc →
  (BCS.compiler g).PreservesCompleteness I
    (fun t => ((t + G : ℕ) : ℝ≥0∞) * (1 - (2 : ℝ≥0∞)⁻¹ ^ B) ^ (g I).T + εc t)
-- %>

-- %<bcsks
/-- The largest round error after its grind: the supremum of `εᵢ(x,θ)·2^(-bᵢ(x,θ))`
over all instances, parameters and rounds. -/
def BCS.Ingredients.errorAfterGrind {I : IOP} (g : BCS.Ingredients I D)
    (ε : I.RoundErrors) : ℝ≥0∞ :=
  ⨆ x, ⨆ θ, ⨆ i, ε x θ i * (2 : ℝ≥0∞)⁻¹ ^ g.b x θ i

/-- Theorem 3.5, knowledge soundness. On a proof `I` with at most `K` rounds, the
transformation preserves knowledge soundness up to `(t + K)·ε̂ + κMT t + εDS t`,
where `ε̂` is the largest round error after its grind. -/
def BCS.KnowledgeSoundnessStatement (g : (I : IOP) → BCS.Ingredients I D) (I : IOP)
    (K : ℕ) (κMT εDS : ℕ → ℝ≥0∞) : Prop :=
  (∀ x θ, (I.fmt x θ).k ≤ K) →
  (g I).MT.MultiExtractable κMT → (g I).DS.Ideal εDS →
  (BCS.compiler g).PreservesKnowledgeSoundness I
    (fun ε t => ((t + K : ℕ) : ℝ≥0∞) * (g I).errorAfterGrind ε + κMT t + εDS t)
-- %>


/-! # Part 4. The LeanVM interactive oracle proof -/

-- %<fields
/-- The base field `K = GF(2^64)` and the challenge field `E = GF(2^128)`, as sets.
(The syntax of the proof does not use their arithmetic.) -/
abbrev K : Type := BitVec 64
abbrev E : Type := BitVec 128
-- %>

-- %<ipar
/-- LeanVM's parameters: the sizes that the prover sends first. -/
structure LeanVmPar where
  logMem     : ℕ           -- κ: the memory has 2^κ words
  rows       : Fin 6 → ℕ   -- row counts of the six instruction tables
  logInvRate : ℕ           -- ν₀: the first code has rate 2^(-ν₀)
-- %>

-- %<layout
/-- One level of the opening. -/
structure Level where
  ℓ : ℕ      -- fold factor: 2^ℓ entries in a row of the committed word
  M : ℕ      -- variables after the folds of this level
  ν : ℕ      -- rate exponent: the word has 2^(M + ν) rows
  ω : ℕ      -- number of queried rows

/-- What the verifier derives from the program and the parameters. -/
structure Layout where
  M      : ℕ           -- variables of the committed stack, 16 ≤ M ≤ 30
  μ      : ℕ           -- depth of the bus trees
  levels : List Level  -- the ladder of the opening, first level first

/-- The layout, or `none` if the sizes are not admissible. Declared; in leanVM:
`readAnnouncedSizes`, `buildLayout`, and the WHIR parameters. -/
axiom layout : LeanIsaProgram → LeanVmPar → Option Layout
-- %>

-- %<roundspec
/-- One round of LeanVM's protocol, in the presentation by moves: what the prover
sends, the grind, and the number of challenges of the verifier's message. -/
structure RoundSpec where
  scalars    : ℕ    -- scalars of E sent by the prover
  rows       : ℕ    -- the word sent by the prover: number of rows (0: no word)
  width      : ℕ    -- words of K in a row
  b          : ℕ    -- the grind: proof-of-work bits before the verifier's message
  challenges : ℕ    -- challenges of E in the verifier's message

/-- The format (Definition 1.1) of a list of rounds. It does not contain the
grinds. -/
def Format.ofRounds (rs : List RoundSpec) : Format where
  k     := rs.length
  A i   := Fin (rs.get i).scalars → E
  Sig i := Fin (rs.get i).width → K
  l i   := (rs.get i).rows
  R i   := Fin (rs.get i).challenges → E
-- %>

-- %<schedule
/-- Challenges needed for `ω` positions among `2^d` rows: a challenge of 128 bits
gives `128 / d` positions. -/
def queryChallenges (ω d : ℕ) : ℕ := (ω + (128 / d) - 1) / (128 / d)

/-- Step 10: the rounds of the opening, level by level. -/
def openingRounds : List Level → List RoundSpec
  | [] => []
  | lv :: rest =>
    List.replicate lv.ℓ ⟨4, 0, 0, 7, 2⟩ ++                   -- (a) fold rounds
    (match rest with
     | next :: _ =>                                          -- (b) not the last
       [⟨lv.ℓ, 2 ^ (next.M + next.ν), 2 * 2 ^ next.ℓ, 15, lv.M⟩,  -- word; z
        ⟨1, 0, 0, 17, queryChallenges lv.ω (lv.M + lv.ν) + 1⟩]    -- c_ood; queries
     | [] =>                                                 -- (c) the last level
       [⟨2 ^ lv.M + lv.ℓ, 0, 0, 17, queryChallenges lv.ω (lv.M + lv.ν)⟩] ++
       List.replicate lv.M ⟨2, 0, 0, 0, 1⟩) ++
    openingRounds rest

/-- Steps 4 to 9 after the bus challenges: grand product, bytecode share, table
sumcheck, public input, Keccak, and the message of ring switching and batching.
Declared; in leanVM: `verifyBusBalance`, `tablePhase`, `publicInputPhase`,
`keccakPhase`, `ringSwitch`. -/
axiom innerRounds : Layout → List RoundSpec

/-- All rounds of LeanVM's protocol, for a layout. -/
def leanVmRounds (L : Layout) : List RoundSpec :=
  match L.levels with
  | [] => []
  | lv :: _ =>
    [⟨0, 2 ^ (lv.M + lv.ν), 2 ^ lv.ℓ, 15, L.M⟩] ++   -- steps 2, 3: stack; grind; z₀
    [⟨1, 0, 0, L.μ - 3, 17⟩] ++                      -- c_ood; grind; α ∈ E^16, β
    innerRounds L ++                                 -- steps 4 to 9
    openingRounds L.levels                           -- step 10
-- %>

-- %<leanvmiop
/-- The rounds for a program, an input and parameters. With sizes that are not
admissible there are no rounds, and the verifier rejects. -/
def leanVmRoundsOf (x : X) (θ : LeanVmPar) : List RoundSpec :=
  match layout x.1 θ with
  | some L => leanVmRounds L
  | none   => []

/-- The format of the LeanVM proof. -/
def leanVmFmt (x : X) (θ : LeanVmPar) : Format := Format.ofRounds (leanVmRoundsOf x θ)

/-- LeanVM's grinding schedule: the proof-of-work bits before the verifier's message
of each round. It is not part of the proof; a compiler takes it as an ingredient. -/
def leanVmBits (x : X) (θ : LeanVmPar) (i : Fin (leanVmFmt x θ).k) : ℕ :=
  ((leanVmRoundsOf x θ).get i).b

/-- The honest prover at rate exponent `ν`: its parameters and its
messages. Declared; in leanVM: `Prover.executableScript`. -/
axiom leanVmProver (ν : ℕ) :
  (x : X) → W x → (θ : LeanVmPar) × Prover (leanVmFmt x θ)

/-- The verifier: its query sets and its decision. Declared; in leanVM:
`verifyExecution`. -/
axiom leanVmVerifier : (x : X) → (θ : LeanVmPar) → Verifier (leanVmFmt x θ)

/-- The LeanVM interactive oracle proof, for the honest prover at rate exponent
`ν`. -/
def LeanVmIOP (ν : ℕ) : IOP where
  Par _ := LeanVmPar
  fmt   := leanVmFmt
  P     := leanVmProver ν
  V     := leanVmVerifier
-- %>

/-! # Part 5. Completeness of the LeanVM interactive oracle proof -/

-- %<leanvmcomplete
/-- Theorem 5.1: for every rate exponent `1 ≤ ν ≤ 4`, the LeanVM proof is perfectly
complete. -/
def LeanVmIOP.Completeness : Prop :=
  ∀ ν, 1 ≤ ν → ν ≤ 4 → (LeanVmIOP ν).PerfectlyComplete
-- %>

-- %<leanvmnargcomplete
/-- The LeanVM argument for a compiler `C`: `C` applied to the LeanVM proof. -/
def LeanVmNARG (C : Compiler D) (ν : ℕ) : NARG D := C (LeanVmIOP ν)

/-- Corollary 5.2: if the compiler preserves completeness on the LeanVM proof up to
`δ`, then the LeanVM argument has completeness error `δ`. -/
def LeanVmNARG.Completeness (C : Compiler D) (δ : ℕ → ℝ≥0∞) : Prop :=
  ∀ ν, 1 ≤ ν → ν ≤ 4 →
    C.PreservesCompleteness (LeanVmIOP ν) δ → (LeanVmNARG C ν).Complete δ
-- %>

/-! # Part 6. Round-by-round knowledge soundness of the LeanVM interactive oracle proof -/

-- %<leanvmrbr
/-- The extractor: list-decode the first word of the prover into candidate stacks
and return the execution held by a candidate that holds a valid one. Declared. -/
axiom leanVmExtractor : (x : X) → (θ : LeanVmPar) →
  (∀ i, (leanVmFmt x θ).PMsg i) → Option (W x)

/-- The state function of the proof (described in the text). Declared. -/
axiom leanVmState : (x : X) → (θ : LeanVmPar) →
  Transcript (leanVmFmt x θ) → Bool

/-- The round errors of Theorem 6.1: `2^-125 · 2^bᵢ`, with `b` LeanVM's grinding
schedule. A grind of `bᵢ` bits brings every one of them down to `2^-125`. -/
def leanVmErrors (ν : ℕ) : (LeanVmIOP ν).RoundErrors :=
  fun x θ i => (2 : ℝ≥0∞)⁻¹ ^ 125 * 2 ^ leanVmBits x θ i

/-- Theorem 6.1: the LeanVM proof has these round-by-round knowledge errors for `ℛ`,
with this extractor and this state function. -/
def LeanVmIOP.RbrKnowledgeSoundness : Prop :=
  ∀ ν, (LeanVmIOP ν).RbrKnowledgeSoundWith (leanVmErrors ν) leanVmExtractor leanVmState
-- %>

-- %<leanvmnargks
/-- Corollary 6.2: if the compiler preserves knowledge soundness on the LeanVM proof
up to `Γ`, then the LeanVM argument has straight-line knowledge soundness error
`Γ` of the round errors of Theorem 6.1. -/
def LeanVmNARG.KnowledgeSoundness (C : Compiler D) (ν : ℕ)
    (Γ : (LeanVmIOP ν).RoundErrors → ℕ → ℝ≥0∞) : Prop :=
  C.PreservesKnowledgeSoundness (LeanVmIOP ν) Γ →
    (LeanVmNARG C ν).KnowledgeSound (Γ (leanVmErrors ν))

/-- With the transformation of Part 3 as the compiler: LeanVM's argument. -/
def LeanVmBCS (g : (I : IOP) → BCS.Ingredients I D) (ν : ℕ) : NARG D :=
  LeanVmNARG (BCS.compiler g) ν

/-- The ingredients grind as LeanVM does: their schedule is LeanVM's. Then the largest
round error after its grind is at most `2^-125`. -/
def UsesLeanVmSchedule (g : (I : IOP) → BCS.Ingredients I D) (ν : ℕ) : Prop :=
  (g (LeanVmIOP ν)).b = leanVmBits
-- %>

end Foundations
