# Verification record

The 27 December 2026 replay used a clean project build directory with a prepared dependency tree. The 31 files covered by [SHA256SUMS](SHA256SUMS) comprise 28 Lean files (4,052 lines including the type audit) and three configuration files. The manifest covers proof inputs only. The preprint and repository documentation can change independently.

- Lean 4.37.0, commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`
- Mathlib v4.37.0, revision `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`
- The default Lake targets are `Fiber` and `Audit`. Run the type inspection separately.

## Reproduction

Start from a fresh checkout with Git and elan on the path. Keep the checked-in toolchain and Lake manifest. The cache command retrieves prebuilt dependencies and may be omitted if they are already available. On Linux, `sha256sum -c SHA256SUMS` is equivalent to the checksum command below.

```sh
set -e
shasum -a 256 -c SHA256SUMS
lake env lean --version
lake exe cache get
lake build
lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
lake env lean -DautoImplicit=false -DwarningAsError=true CheckType.lean
lake env leanchecker
lake env leanchecker Audit
lake env leanchecker --fresh Audit
shasum -a 256 -c SHA256SUMS
```

The recorded build completed successfully with 5,959 jobs. Both direct Lean invocations and all three checker runs exited with status 0. The fresh replay includes imports and starts from an empty kernel environment. The recorded verbose form was `lake env leanchecker --fresh --verbose Audit`. The job count can depend on the build environment.

## Statements and dependencies

Each `#print axioms` command in [Audit.lean](Audit.lean) reported exactly `[propext, Classical.choice, Quot.sound]`.

[CheckType.lean](CheckType.lean) inspects the distinct constants occurring in each elaborated theorem type, including implicit arguments. It rejects local constants and declarations outside the module roots `Init`, `Lean`, `Std` and `Mathlib`. This check concerns the statements. Their proofs use the local modules in [Fiber](Fiber/).

| Theorem | Distinct constants in type | Project constants in type |
| --- | ---: | ---: |
| `optical_fiber` | 235 | 0 |
| `no_regular_end_collar` | 93 | 0 |
| `no_regular_product_slicing` | 86 | 0 |

An additional source scan returned zero matches for the following tokens. With ripgrep, exit status 1 means no match.

```sh
rg -n -w 'sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|sorryAx|ofReduceBool|ofReduceNat|run_tac' Audit.lean CheckType.lean Fiber.lean Fiber/*.lean
```

## Proof guide

- [Certificate](Fiber/Certificate.lean) combines the body, port, wall, measure and transmission results.
- [Flight](Fiber/Flight.lean), [Charts](Fiber/Charts.lean), [Jacobian](Fiber/Jacobian.lean) and [Flux](Fiber/Flux.lean) give the first-hit and chord identities.
- [Regular](Fiber/Regular.lean), [Invariant](Fiber/Invariant.lean) and [Motion](Fiber/Motion.lean) handle exceptional sets and the physical event rules.
- [Drift](Fiber/Drift.lean), [Rays](Fiber/Rays.lean) and [Transfer](Fiber/Transfer.lean) prove the strict drift, recurrence and conclusions for unweighted position and direction measures.
- [Slicing](Fiber/Slicing.lean) and [Product](Fiber/Product.lean) prove the local rank obstruction.

The auxiliary orbit reflects at an exposed end to define a measure-preserving map. The optical trajectory stops at its first subsequent end hit. The formal results concern the specified two-component reflecting surface. They do not certify the supplementary arguments in Section 6 of the paper or a choice of interpretation of the original question.
