# Youvan.ai v0.3.0

> **Compact GitHub web-upload edition.** This repository contains the source files, frozen parent certificates, active v0.3.0 result, integrity manifest, and tests required to rebuild and audit the prospective four-state transfer.

## Prospective Source-Theorem Transfer to a Direct Stratified Four-State Operation Benchmark

Recommended repository name:

```text
youvan-ai-v0.3.0-direct-stratified-world-transfer
```

Public release: **Youvan.ai v0.3.0**  
Internal Theory-Preserving Ontogenesis lineage: **v3.13.0**

This release freezes a theorem schedule derived from the complete three-element operation universe and evaluates it prospectively on a deterministic benchmark constructed directly on a four-element carrier. The benchmark is structurally stratified; it is not presented as an external, historically blind, or uniformly random sample.

## Starting point

The lineage begins with one anonymous binary operation on `{0,1,2}`:

```text
2 0 1
1 2 2
0 1 0
```

Its compact code is `2873`. Repeated term composition reaches all 19,683 binary operations on the three-element carrier. Exact analysis of that universe produced 644 literal-minimal source theorems in a portable 27-predicate language.

Youvan.ai v0.2.0 froze a 256-query schedule by ranking these source theorems first by clause width, then by negative-literal count, and finally by a deterministic hash tie-break:

```text
v0.2.0 result identity:
57f9917dc614cf2365b2657b8e638ffc33a1fee7ce0d356f58b61df5215d0dab

successor schedule identity:
d2b80b016058ca22b887b74bdc70a503bc4b866d1d1be9fbfca1de93296446d6
```

The v0.3.0 verifier regenerates this schedule and fails closed unless its hash matches exactly.

## Direct stratified target

The benchmark contains exactly 16,384 unique binary operations on `{0,1,2,3}`. No three-element operation table is used as a target constructor.

| Four-state stratum | Unique operations |
|---|---:|
| All conservative operations | 4,096 |
| Hash-selected commutative operations | 2,048 |
| Hash-selected idempotent operations | 2,048 |
| Affine operations over the four-element vector space | 1,022 |
| Previously unseen order-four quasigroups | 432 |
| Left-unary operations | 192 |
| Right-unary operations | 192 |
| Hash-selected unrestricted tables | 6,354 |
| **Total** | **16,384** |

Duplicates across strata are removed in frozen public order. The unrestricted tables are selected by a SHA-256-derived affine permutation of all 32-bit table codes.

The benchmark covers:

```text
16,384 / 4,294,967,296
= 1 / 262,144
= 0.0003814697265625%
```

of all four-element binary operations. Every completeness statement in this release is therefore **benchmark-complete**, not complete over all order-four operations.

## Vocabulary quality

All 27 portable predicates occur positively and negatively in the target. Selected positive counts are:

```text
associative: 285
group: 16
quasigroup: 576
semilattice: 24
commutative: 2,251
conservative: 4,096
idempotent: 6,178
simple: 12,353
```

There are no empty or universal predicates. The only exact extent alias is the implementation-level equality:

```text
associative = semigroup
```

The canonical informative target vocabulary therefore contains 26 distinct extents.

## Benchmark-complete transferred theory

Exhaustively testing all 644 source theorems on the declared target gives:

```text
486 exact target clauses
288 literal-minimal exact target clauses
79-clause propositionally irredundant benchmark-complete basis
```

These values define the recall denominator independently of query ranking.

## Prospective 256-query result

| Policy or control | Exact | Literal-minimal exact | Raw basis | Basis entailment | Theorem entailment |
|---|---:|---:|---:|---:|---:|
| **Frozen v0.2.0 shortest-first** | **203** | **192** | 74 | **54 / 79** | **209 / 288** |
| Historical v0.1.0 active-memory policy | 203 | 191 | 72 | 54 / 79 | 204 / 288 |
| Shape-matched syntax controls, mean | 57.06 | 48.13 | 43.64 | 11.09 / 79 | 49.27 / 288 |
| Shape-matched syntax controls, maximum | 72 | 61 | 55 | 17 / 79 | 64 / 288 |
| Exact-source shape-identical tie controls, mean | 202.08 | 190.92 | 73.30 | 55.33 / 79 | 206.88 / 288 |
| Exact-source shape-identical tie controls, range | 197–207 | 186–196 | 70–78 | 53–60 / 79 | 188–226 / 288 |
| Identical-pool random order, mean | 193.67 | 115.97 | 77.16 | 36.61 / 79 | 178.22 / 288 |
| Identical-pool random order, maximum | 206 | 128 | 89 | 47 / 79 | 216 / 288 |

The frozen schedule attains:

```text
68.35% recall of the benchmark-complete transferred basis
72.57% recall of the benchmark-complete literal-minimal theorem pool
```

It decisively exceeds syntax-only controls and all unrestricted source-pool random orderings on direct literal-minimal theorem yield.

## Tie-break robustness correction

The frozen schedule contains every available source theorem in these shape classes:

```text
width 2, 0 negative literals: 4
width 2, 1 negative literal: 108
width 2, 2 negative literals: 95
width 3, 0 negative literals: 23
```

The budget then permits only 26 of the 162 source theorems having width 3 and one negative literal. The original v0.2.0 schedule chooses those 26 by a fixed hash.

This release now evaluates 64 deterministic controls that preserve the **exact same source-theorem status and width/sign profile** while changing only the within-shape hash tie-break. Relative to the frozen schedule:

```text
15 / 64 controls have more exact hits
12 / 64 have more direct literal-minimal hits
34 / 64 entail more benchmark-basis clauses
23 / 64 entail more benchmark theorems
```

The corrected interpretation is therefore:

```text
short, low-sign-complexity source theorems transfer robustly;
the particular frozen hash tie-break is not privileged.
```

The prospective transfer claim remains valid because the frozen schedule was selected before target verification. The added control narrows what should be attributed to the ranking policy.

## The raw-basis paradox

Forty-seven of 64 unrestricted random source-theorem orderings produce a raw irredundant basis larger than the frozen policy's 74 clauses. They nevertheless retain less benchmark-complete theory on average.

```text
basis size measures presentation size;
theory recall measures retained knowledge.
```

A self-training mathematical system should optimize certified semantic coverage, compression, counterexample elimination, or another monotonic objective rather than maximize one irredundant presentation's clause count.

## Budget progression

| Queries | Frozen shortest-first theorem entailment | Historical active-memory entailment |
|---:|---:|---:|
| 64 | 64 / 288 | 33 / 288 |
| 128 | 122 / 288 | 101 / 288 |
| 256 | 209 / 288 | 204 / 288 |

Shortest-first structure is especially valuable at restricted budgets.

## Developmental conclusion

This release establishes that theorem knowledge extracted from the complete three-element operation universe remains strongly enriched on a directly generated, structurally diversified four-element benchmark.

The robust transferable feature is the preference for short clauses with low sign complexity. The exact within-shape hash order remains underdetermined.

The next release should be **Youvan.ai v0.4.0 — Multi-Panel Transfer Robustness**: freeze many independently salted four-state benchmark panels, report mean and worst-panel recall, measure tie-break variance and per-stratum performance, perform leave-one-stratum-out tests, and reserve an untouched final panel. Order-five or signature transfer should follow after the ranking principle survives multiple independently generated target worlds.

## Reproducibility maintenance

The release implementation memoizes immutable clause pools and uses exact top-k hash selection for shape-matched controls instead of sorting unused candidates. This is a semantics-preserving optimization: the frozen schedule, target benchmark, theorem counts, control summaries, and mathematical conclusions are unchanged. The bound source hash and result identity are regenerated accordingly.

## Reproduction

Python 3.13 or later is required. There are no third-party runtime dependencies.

Build the result:

```bash
python cross_world_transfer.py cross-world-transfer \
  --source-dir . \
  --output RESULT_CROSS_WORLD_TRANSFER.json
```

Rebuild and compare the frozen result:

```bash
python cross_world_transfer.py audit-cross-world-transfer \
  --source-dir . \
  --result RESULT_CROSS_WORLD_TRANSFER.json
```

Run through the unified wrapper:

```bash
python reproduce.py --stage v030 --output-dir reproduced_v030
```

Run the fast test suite:

```bash
python -m unittest discover -v
```

Run the full benchmark rebuild as an integration test:

```bash
YOUVAN_RUN_SLOW_TESTS=1 python -m unittest discover -v
```

On Windows Command Prompt:

```text
set YOUVAN_RUN_SLOW_TESTS=1
python -m unittest discover -v
```

Verify package integrity:

```bash
sha256sum -c MANIFEST.sha256
```

## Principal files

- `cross_world_transfer.py` — direct stratified target generator, exact verifier, controls, recall analysis, counterexamples, and fail-closed rebuild.
- `RESULT_CROSS_WORLD_TRANSFER.json` — frozen corrected v0.3.0 result, public schedule, and all control summaries.
- `RESULT_AUTONOMOUS_SYNTAX_TREE_MUTATION.json` — exact three-world parent boundary.
- `reproduce.py` — unified reproduction wrapper.
- `test_cross_world_transfer.py` — fast artifact tests and opt-in full rebuild test.
- `REVISION_NOTES.md` — corrections made after the independent technical audit.
- `MANIFEST.sha256` — archive integrity manifest.

## Claim boundary

This release does not establish uniform transfer across all four-element operations, transfer to order five, transfer to another signature, autonomous benchmark invention, natural-language mathematical understanding, or general mathematical intelligence. The target was designed in this stage for structural diversity and must not be represented as an untouched external benchmark.
