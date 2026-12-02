"""The notes on leanVM: for each Lean definition of the text, its analogue in leanVM's
formal/ (pull request 916, head ab5e5176d), or in VCVio / ArkLib at the revisions that PR
pins. make_book.py shows them beside the Lean. Markup: `code`, $math$.
"""

HEADER = "In leanVM (pull request 916), VCVio and ArkLib."

# key -> list of (ours, text)
H = {}

H['relation'] = [
 ("`X`, `W`", "the same as `ProgramAndInput` and `Execution` (`Zkvm/Statement/LeanVm.lean`, `Isa/Statement/LeanIsa.lean`)."),
 ("`ℛ`", "differs from the relation of leanVM's knowledge soundness, which is `ValidExecution ∧ WithinLimits` (in `LeanVM.KnowledgeSoundness`). Ours adds `committedSize ≤ 2^30`. We added this size bound because completeness needs it: it is a hypothesis of leanVM's `IsHonest` and `CompletenessFor`. So `ℛ` is leanVM's relation of completeness, and its relation of soundness is larger."),
]

H['params'] = [
 ("`Format`", "no analogue. In leanVM the rounds are not data: they are implicit in the tree of a `VerifierProgram` (`Iop/Statement/Verifier/Program.lean`). The closest explicit object is ArkLib's `ProtocolSpec`."),
 ("`PMsg`, `R`", "(almost) the events `Ev.read`, `Ev.commit` and `Ev.sample` (`Iop/Statement/Verifier/RoundByRound.lean`). A challenge is one element of `E`; a verifier message is a maximal run of them."),
 ("no proof of work", "differs from leanVM, where a grind is a move of the verifier program: `VerifierProgram.grind bits`. In its interactive reading that move is empty, and soundness is discounted by `grindDiscount`. Ours has no such move: grinding belongs to the compiler (Part 3)."),
]

H['iop'] = [
 ("`Prover`", "(almost) equivalent to `Iop.Prover.Script` (`Iop/Statement/Verifier/Script.lean`), a tree of the prover's moves in place of a function of the verifier's messages."),
 ("`Verifier`", "(almost) equivalent to `Iop.VerifierProgram Bool`, where queries stand where they are made and not at the end; its runs are `after`, `Reach`, `interact`."),
 ("`IOP`", "no bundled analogue: leanVM passes a program and a script separately. Nearest bundles: `Snark.SnarkPiop` (a polynomial IOP for a commitment scheme) and ArkLib's `OracleProof` and `OracleReduction` (`ArkLib/OracleReduction/Basic.lean`)."),
 ("`Par`, `fmt`", "no analogue: the parameters are the first scalars a program reads (`readAnnouncedSizes`; `SnarkPiop.Announcement`)."),
]

H['complete'] = [
 ("`PerfectlyComplete`", "(almost) equivalent to `VerifierProgram.AlwaysAccepts` (`RoundByRound.lean`): acceptance for every choice of the challenges, which is probability one. leanVM's is a property of one script against one program; the relation is added by `IsHonest`."),
 ("`Pr`", "leanVM uses VCVio's `Pr{…}[…]` over `ProbComp`."),
]

H['rbr'] = [
 ("`Transcript`, `tr`", "(almost) `List Ev`, a history, with `VerifierProgram.Reach`."),
 ("`IsStateFunction`", "(almost) equivalent to `Iop.StateFunction` (`Iop/Statement/Verifier/Knowledge.lean`): the same three properties, on histories."),
 ("`RbrKnowledgeSoundWith`", "differs from `Iop.RbrKnowledgeSound`, which is the form of WHIR's paper: an implication (a flip probability above the error gives a witness), an extractor on the prefix, which reads challenges, errors indexed by the prefix, and a discount `grindDiscount` for the grinds, which ours leaves to the compiler. Ours, the book's form, follows from it when the extractor reads prover messages only. ArkLib: `rbrKnowledgeSoundness`, `KnowledgeStateFunction` (`ArkLib/OracleReduction/Security/RoundByRound.lean`)."),
 ("in proofs", "leanVM works with `Spec`, a doom predicate with a potential (`RoundByRound.lean`)."),
]

H['oracle'] = [
 ("`OracleDist`, `RPM`", "(almost) equivalent to `Common.lazyRandomPermutation` with `RandomPermutationOracles` and `runWithRandomPermutation` (`Common/Statement/RandomPermutation.lean`). Ours samples the whole permutation at once; leanVM's samples it lazily, one answer at a time, and also provides coins. Every experiment has the same distribution in both; this is not proved."),
 ("`OracleComp`", "VCVio's `OracleComp` (`VCVio/OracleComp/OracleComp.lean`), which leanVM uses. Ours is its special case with one oracle and no coins."),
 ("`Trace`", "(almost) `Common.OracleQueryLog`, VCVio's `QueryLog`, recorded by `loggedOracles`; it also records coins."),
 ("`QueryBound`", "(almost) equivalent to `Common.QueryCostAtMost` with `permutationCallCost` (VCVio's `IsQueryBound`). Both are worst case over all paths; leanVM's counts calls of $\\pi$ and $\\pi^{-1}$ and lets coins free."),
]

H['narg'] = [
 ("`NARG`", "no direct analogue in leanVM. Its `Snark.Argument` (`Snark/Statement/Compiler/Snark.lean`) is narrower: statements, a `Seeding` and a verifier program, from which verifier and prover are derived in one fixed way (`Argument.verifier`, `Argument.prover`). An equivalent general notion is ArkLib's `NonInteractiveReduction`, with `NonInteractiveProver` and `NonInteractiveVerifier` (`ArkLib/OracleReduction/Basic.lean`), taken with output statement `Bool`. VCVio has no argument type."),
 ("`Par`", "no analogue: as for `IOP`, the parameters are the first scalars of the proof stream, read by `readAnnouncedSizes`."),
 ("`Proof`", "(almost) equivalent to `Iop.Proof` (`Iop/Statement/Verifier/Program.lean`), a stream of scalars and Merkle openings. Ours is any type and may depend on the instance and the parameters."),
 ("`Option`", "as in `Argument.prover`, which returns `Option Proof`."),
]

H['nargcomplete'] = [
 ("`CompletenessAdversary`, `completenessExperiment`, `NARG.Complete`", "(almost) equivalent to `LeanVM.CompletenessAdversary`, `completenessExperiment` and `LeanVM.Completeness` with `completenessBound` (`Statement/LeanVm.lean` since pull request 964, merged on 1 December 2026): the adversary queries $\\pi$ and $\\pi^{-1}$ and chooses the statement and the execution, then the honest prover and the verifier run with the same permutation, and the event is that the choice is valid and the proof is rejected or missing. Differences: leanVM's adversary has coins that are not counted and also chooses the rate exponent (`CompletenessChoice`), which ours fixes with the honest prover; and leanVM's definition is for its one argument, ours for any `NARG`."),
 ("before pull request 964", "a fixed statement: `Argument.completenessExperiment` with `LeanVM.CompletenessFor` (pull request 916), the case $t=0$."),
 ("`NARG.PerfectlyComplete`", "not used by leanVM, whose argument has a completeness error."),
]

H['nargks'] = [
 ("`NARG.Extractor`", "differs from `Snark.StraightLineExtractor X W` (`Compiler/Snark.lean`), which has the type `(x : X) → OracleQueryLog → Proof → Option (W x)`: it does not receive the verifier's trace, and its log also holds the adversary's coins. Ours follows the book, as does ArkLib's `Extractor.Straightline`, which receives both query logs."),
 ("`ProverTraceOnly`", "holds by type in leanVM."),
 ("`KnowledgeSoundWith`", "(almost) equivalent to `Argument.KnowledgeSound` with `Argument.knowledgeExperiment`, `Adversary` and `Outcome`: the same game, with an adversary that has coins and a cost counted by `QueryCostAtMost`. ArkLib: `Verifier.knowledgeSoundnessWith` (`ArkLib/OracleReduction/Security/Basic.lean`), where the statement is fixed in advance."),
]

H['extractorprogram'] = [
 ("`Machine`", "(almost) leanVM's cost machine: `Program` and `outputWithin program sizeBound budget input` (`Cost/Statement/Machine.lean`). Ours abstracts the machine; leanVM fixes one."),
 ("`ExtractorProgram`", "(almost) `LeanVM.extractorComputedBy` (`Zkvm/Statement/CostMachine.lean`) with `leanVmKnowledgeExtractorSizeBound` and `leanVmKnowledgeExtractorBudget`. leanVM's budget depends on the stack size that the proof announces and on the number of permutation queries; ours on the proof and the number of queries."),
 ("`KnowledgeSoundProgram`", "(almost) the end statement `LeanVM.KnowledgeSoundness (extractorComputedBy P)`. Its relation is `ValidExecution ∧ WithinLimits`, without our size bound."),
]

H['compiler'] = [
 ("`Compiler`", "no analogue as a type: leanVM has one compiler, the compiled reading of a verifier program, packaged as `Snark.Argument` (`SnarkPiop.argument`). ArkLib has transformations as functions: `Reduction.fiatShamir` (`ArkLib/OracleReduction/FiatShamir/Basic.lean`) and `ArkLib/OracleReduction/BCS/Basic.lean`."),
 ("`PreservesCompleteness`, `PreservesKnowledgeSoundness`", "the shape of `Snark.GenericComplete` and `Snark.GenericKnowledgeSound` (`Compiler/Snark.lean`), which say this of leanVM's compiler for every program that meets their contracts. There the hypotheses are a `SnarkPiop` with a `PolyCommitment` and `AlwaysAccepts`, and not the notions of Part 1."),
]

H['none'] = []
