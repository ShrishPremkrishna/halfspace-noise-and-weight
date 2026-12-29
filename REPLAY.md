# Replaying both intervals and the weight bounds

## Prerequisites

Use a fresh Git checkout on a Unix-like system with Bash, Git, Make, Python 3.10 or later and [elan](https://github.com/leanprover/elan). Set up the Lean toolchain named by [lean-toolchain](lean/lean-toolchain). It is Lean 4.37.0-rc2, commit `97c12b4b3a30da846df0acb6ea9bedffa21428ea`. The mathlib revision is `0c200c9b54fe785fbaeea52be8f47c60245788bc`. The commands below start in this repository's root and share one shell. No Python packages are needed.

For the paper alone use a TeX Live distribution with latexmk, pdfLaTeX, amsart, Latin Modern, geometry, booktabs, microtype and hyperref. The PDF build is independent of Lean.

```bash
python3 check.py
make pdf
```

The small check covers constants, label coverage and the source layout. Only the proof build establishes the inequalities. The output paper is `paper/gap.pdf`.

## Sources

The two noise inputs are [Noise stability of halfspaces against the Gaussian limit of majority](https://github.com/ShrishPremkrishna/halfspace-noise-stability/tree/fc1d8cf31119dade6875449fc20848c3ebf56053) and [Noise stability of halfspaces at correlation one half](https://github.com/ShrishPremkrishna/halfspace-noise-half/tree/c32ec60ea26d19b53437c354c1252acc3ceaa76b). The latter's `Challenge.lean`, `Controls.lean` and `Third/` are included verbatim. Preparation compares them with Git objects at that commit.

The weight argument uses [Every halfspace has Fourier weight more than 2/π on degrees 0 and 1](https://github.com/ShrishPremkrishna/halfspace-two-over-pi/tree/10e8360b06c85a1f6429d9067019b78d89164671), 27 December 2026. The paper and build read the same revision from [lean/WEIGHT_REVISION](lean/WEIGHT_REVISION). During preparation the weight tree `lean/Half` must be `1f3e69609aad7d1f42cd328df912bed6da428bfb`, with the build script and manifest pinned in [replay.py](lean/replay.py).

```bash
set -eu
export PATH="$HOME/.elan/bin:$PATH"
elan toolchain install "$(cat lean/lean-toolchain)"
unset SEED_FROM KEEP DRAFT REBUILD ONE_MODULE
export JOBS=1 LEAN_THREADS=1 LEAN_NUM_THREADS=1
git clone https://github.com/ShrishPremkrishna/halfspace-noise-stability.git ../noise-paper
git -C ../noise-paper checkout --detach fc1d8cf31119dade6875449fc20848c3ebf56053
git clone https://github.com/ShrishPremkrishna/halfspace-noise-half.git ../center-paper
git -C ../center-paper checkout --detach c32ec60ea26d19b53437c354c1252acc3ceaa76b
export NOISE="$(cd ../noise-paper/lean && pwd)"
export CENTER="$(cd ../center-paper/lean && pwd)"
rev=$(cat lean/WEIGHT_REVISION)
git clone https://github.com/ShrishPremkrishna/halfspace-two-over-pi.git ../weight-paper
git -C ../weight-paper checkout --detach "$rev"
```

## One clean build

```bash
export WEIGHT="$(cd ../weight-paper/lean && pwd)"
python3 lean/replay.py prepare --weight "$WEIGHT" --noise "$NOISE" --center "$CENTER"
(cd "$WEIGHT" && lake exe cache get)
export LEAN_PACKAGE_DIR="$WEIGHT/.lake/packages"
(cd "$WEIGHT" && ./check.sh closed)
export TWO_OUT="$WEIGHT/.out"
python3 -u lean/replay.py prove
python3 -B check.py --lean
```

Preparation checks source pins and agreement of the weight and noise package lists. It writes the 170 modules in the combined import closure of Noise.AssembleCompact, Noise.NearWalsh, Noise.EndLoss and Half.Szarek under `lean/.reg`. The two proofs originally shared module names. [rename.py](lean/rename.py) changes the import prefixes Half and Noise to RegHalf and RegNoise and replaces the identifier Halfspace by Regular. It leaves both input checkouts untouched. The near-one theorem and all-correlation regular theorem are cited in Corollary 2.3. Their full proofs are outside this build.

The weight command checks the closed proof including its finite certificates. No seed is needed. For an interrupted weight build see its own replay guide and resume with `KEEP=1 ./check.sh closed`. Allow about 23 core-hours for that library on a recent Mac, about 2.1 GB of compiled weight objects and space for Lean, mathlib and its cache. Allow at least 3 GB additional disk for the proof export and logs and ample memory for the independent checkers. For a trusted completed weight build use the existing `TWO_OUT` and matching external `LEAN_PACKAGE_DIR`, omitting the two subshells invoking Lake and check.sh.

The command `python3 -u lean/replay.py prove` requires that `lean/.out` be absent. It checks the independent statement over mathlib, compiles the renamed noise library, the central library and all local proofs serially, then compiles two specification environments separately. The final command, `python3 -B check.py --lean`, uses these objects to check the indexed names. Lean runs with `-j1 -DElab.async=false` and a memory limit of `-M 4096`. The five modules Gap/Main, Gap/NearZero, Gap/Stability, Gap/Final and JointCheck and the indexed-name check use `-M 8192` for the larger imports. Inspect the individual logs in `lean/.out`. A deprecation warning for `dif_neg` is possible. Expect `All expected axiom reports passed.` and `Comparator inputs ready.` If interrupted, repeat preparation and the local proof in a fresh checkout. The optional environment variable `MIN_FREE_KIB` sets a disk floor for compilation and export.

## Independent specifications and kernels

[JointStatement.lean](lean/JointStatement.lean) defines the cube, signs, level-one sum, noise polynomial and propositions using only mathlib. [JointCheck.lean](lean/JointCheck.lean) proves them by matching the three developments. It prints axiom reports for nine comparison targets, the conditional remaining-range assertion and two boundary tests. The allowed axioms are propext, Classical.choice and Quot.sound. [JointTargets.txt](lean/JointTargets.txt) declares the same twelve targets as assumptions solely for the comparator. No proof imports this specification. The altered environment replaces the numerator 2 by 3 in the target for Theorem 1.1 alone.

Use the binaries from the pinned toolchain's bin directory. If absent, put matching [leanexport](https://github.com/leanprover/lean4export) (export format 3.1.0), [nanoda_bin](https://github.com/ammkrn/nanoda_lib) (0.4.31) and con-leche on PATH. The toolchain directory takes precedence. Keep the environment from the proof build.

```bash
python3 -B lean/kernels.py export
python3 -B lean/kernels.py nanoda
python3 -B lean/kernels.py compare
python3 -B lean/kernels.py reject
```

The export step refuses to overwrite files. It checks every requested root in the declaration stream, rejects diagnostics and records digests and sizes under `lean/.out/kernels`. The proof includes the twelve public targets and the additional proof roots listed in [kernels.py](lean/kernels.py), with transitive dependencies. Nanoda checks the proof with the three-axiom allowlist. The comparator runs con-leche in verified mode against all twelve targets. Only after a successful comparison can the control reuse the verified proof in trusted mode. Success of the control requires exit 1 and a type mismatch at `Joint.verifiedNearZero`. Read the logs as well as the exit status.

For lower peak disk use during nanoda, run `python3 -B lean/kernels.py stream` before export and omit the nanoda command above. This sends the exporter output through a pipe and saves its hash. The later export must match. Con-leche uses regular files. Run one checker at a time. To measure the proof without storing it use `python3 -B lean/kernels.py measure`.

## Verification record

On 27 December 2026 a clean build on arm64 macOS compiled 233 modules, including 63 local sources and 170 renamed inputs. It used one compiler thread. After the first 201 modules, including all 15 dominant-coordinate files, Lean stopped with a memory exception at Gap/Main under `-M 4096`. We verified the source bytes and the list of completed objects, retained that prefix of the same build, and resumed at Gap/Main with the higher limit listed above. The two runs took 887 and 161 seconds including the interruption and preparation. Gap/Mixed reported the deprecated spelling `dif_neg`.

The twelve joint declarations, including the open and closed dominant-coordinate results and the implication for an odd lift, and the 13 declarations audited in Gap/Final reported exactly propext, Classical.choice and Quot.sound. Both comparator environments compiled. The check of the claim table resolved 400 distinct public declaration names against the combined import and checked the source names of four private lemmas. It also checked the eight scalar polynomials of Section 8 with rational arithmetic. The comparison between Lean statements and mathematical prose is an AI review.

We reused the external Mathlib cache and the separately built weight proof. All 2,930 weight source and object hashes matched the table `lean/replay/fresh.tsv` of the pinned weight paper. The external checks on earlier proofs do not establish acceptance of this combined export.

The following executable hashes identify the external verification tools on this system.

| Program | Digest |
|---|---|
| leanexport | `748692e11022c0d73fc0d206631b47520efae6de8cd883c4f4f3ce86b592cd17` |
| nanoda_bin | `f3fcbe67999ab41acba0a24d8e979709d7fa8668bedaedcbc05d62a645915778` |
| con-leche | `dc922ec3445aa87a3938adff9c4fa5c0c5bca06bc8efa3f18946a36d295f9545` |

On 29 December 2026 the independent checkers nanoda and con-leche accepted the proof of all twelve statements with everything it uses, and con-leche refused the altered statement.
