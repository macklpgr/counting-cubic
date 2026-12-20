# Counting cubic hypohamiltonian graphs of prescribed girth

Mack Grenfell · Preprint v1 · 20 December 2026

[Read the manuscript](output/pdf/many.pdf) · [LaTeX](many.tex) · [Verification transcript](verification.txt)

The paper contains the proofs and the finite integer recurrences. Everything needed to replay the calculations is here except the software and its libraries. The scripts run locally, one job at a time. They do not construct graphs on the astronomical orders in Theorem 2.

How many cubic graphs have no Hamiltonian cycle, yet gain one after the deletion of any vertex? We count distinct graphs with a prescribed shortest cycle length. At every fixed girth of at least four, the logarithm of the count is $(n/2)\log n + O(n)$ for even $n$ tending to infinity. The paper gives uniform estimates for growing girth and two explicit existence ranges.

The proof is written mathematics. The programs below check recurrences, finite cases and individual lemmas. Neither main theorem has been fully formalised.

## Replay

From this directory run

```sh
./build.sh
./verify.sh --python
```

For the full replay, including Lean, run

```sh
./verify.sh > tmp-replay.txt
diff -u verification.txt tmp-replay.txt
rm tmp-replay.txt
```

The first script regenerates the two vector figures and builds the PDF. It uses cached Tectonic resources. When Poppler is available it also checks the extracted text for unresolved references. The second script runs all Python checks, then typechecks the Lean files. Keep Python assertions enabled. A different software version or platform can change the version lines in the transcript.

| Component | Environment used |
|---|---|
| Python | 3.10.9 with the standard library for all mathematical checks |
| Figures | ReportLab 5.0.0, only needed to regenerate the figures |
| Typesetting | Tectonic 0.17.0, A4, Palatino, offline mode |
| Lean | 4.24.0 with Mathlib v4.24.0 at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` |

Put Lean on the path and set `LEAN_PATH` to a built Mathlib environment with its dependencies. For example, run `lake env sh /absolute/path/to/paper/verify.sh` from a configured Mathlib project. The directed-edge proof imports a temporary compiled copy of `EvenPowers.lean`. The script removes it after the run.

With a separate TeX installation the supplied figure PDFs can be used as they stand. Run `xelatex many.tex` until the references stabilise. The checked build used Tectonic. On a fresh Tectonic installation lacking a local bundle, the first build requires the appropriate TeX resources.

## What to check

The filenames in the table are relative to [checks](checks/). The capital H in the integer recurrence output denotes the paper's safety threshold h.

| Question | Reproduction and scope |
|---|---|
| What finite calculations does the proof use? | `bounds.py` checks the inequalities in Section 13 by integer arithmetic for every even threshold from 62 to 92. It also computes the four-step maxima, the 12-step jump maxima and the rounding residues. The induction beyond 92 is in the paper. |
| Is there a second implementation? | `audit.py` counts walks by offsets and incoming directions in both orientations. It also derives the five-state matrix from six directed slots. `margins.py` independently checks the jump suffix calculation and samples 252 exact rounding residues across the parameter range of Section 12. The uniform inequalities are proved in the text. |
| Do the deletion rules work on examples? | `assembly.py` exhausts the tree selections with reduced port pairings. `routes.py` tests every padded deletion on a width-five ring in both directions. `check.py` and `rotations.py` test local cuts, actual path components, reversals and retries. These examples do not estimate probabilities. |
| Is the unused suffix counted? | `exchange_check.py` checks the reverse multiplicity for 657,524 tagged exchanges up to six indices, allowing all arcs. `separate.py` tests the preliminary move and its inverse up to seven indices. |
| What does Lean cover? | `Junction.lean` checks connectivity after reduction to terminals. `Mixing.lean` checks the five-state stationary weights and common row bound. `EvenPowers.lean` and `DartCut.lean` prove operator and directed-edge estimates. |
| Which counting statements are formal? | `Counting.lean` and `PivotBalls.lean` treat the changed-edge recurrence, walk and pivot bounds, and selected constants. `Inverse.lean` bounds the reverse multiplicity for the distant-tag step under the stated record conditions. The preliminary separation argument is on paper. `Backwards.lean` checks an integer-parameter version of the weighted backward search under explicit degree, conflict and cut assumptions. |

The correspondence between the abstract Lean hypotheses and the constructed graphs, the adaptive exposure argument and the full graph theorems remain written mathematics. The exact rational escape check in Lean uses the special choice of constants available at c = 4. The continuous range c > 32/9 uses the proof in Sections 6–9.

## Authorship

Mack Grenfell directed this work. OpenAI Codex generated the constructions, proofs, manuscript, illustrations and checks. Three fresh Codex reviewers examined routing, multiplicities and numerical estimates. The earlier construction also received feedback from Claude Fable, Claude Opus and Gemini Neon. No independent human verification is claimed. No claim of priority is made.
