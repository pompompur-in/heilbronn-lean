# Heilbronn triangle lower bound for every rational saving below 1/5378

`Submission.lean` proves `Race.bound : BigOSpeedrun.HeilbronnTriangle.Bound ((1 : ℚ) / 5379)`:
for all sufficiently large `n` there are `n` points in the unit square in which every
triangle has area at least `c n^(-2+η)` for a fixed `c > 0`, at `η = 1/5379`. The theorem
`Race.saving_improves` records `1/6519 < 1/5379`. The family theorem
`Heilbronn.Giraudin.giraudin_bound_of_lt` covers every rational `0 ≤ η < 2/10756 = 1/5378`;
the endpoint is open in this argument.

Almost none of this is new here. The composite-modulus and Frobenius digit construction is
David Niedbala Giraudin's, the Lean formalization is Max Petersen's, the short-list digit
design is André Röhrig's, and the ray-partner pair-collision counting, the determinant
alternation and the row-three shift that brought the window to 218 positions are as credited
below. What this repository adds is one change to the digit design: the inserted degree-zero
control term is removed, which lets the row-two top shift drop to zero. That shortens the
digit window from 218 positions to 180, raises the limiting saving from `2/13036 = 1/6518` to
`2/10756 = 1/5378`, and gives a submitted saving of `1/5379` in place of `1/6519` — larger by
21.2%. The problem statement, the dependency pins and every other part of the argument are
unchanged. `NOTICE` records the chain in full.

## What changed

The parent is Max Petersen's `heilbronn-triangle` branch of
[mvp593/math](https://github.com/mvp593/math) at commit
`3c7563a3f479870bd1800a6dbfdf533b39b316f8`, which reached every rational saving below
`1/6518` with a 218-position window.

The mathematical change is in four files:

- `Submission/DigitDesign.lean` — `TopDigit₂` becomes the single option `⟨1,0,6⟩`. Its height
  is zero, so all three top shifts are zero and `top_total` is zero. The inserted
  degree-zero control option, and with it the exclusion lemmas that kept the control off the
  target degree, are gone. `select_design_positions` runs at target 179 instead of 217.
- `Submission/EncodingIdentity.lean` — the factorization
  `ξ^(2+2q+q²) = Nm(ξ)² · (ξ⁻¹)^(q²)`, read off at the zeroth power-basis coordinate. It
  holds at `ξ = 0` as well, both sides being zero.
- `Submission/GiraudinControlColumn.lean` — the label statistic is now
  `galoisField3Psi p ξ = galoisField3Phi p (ξ⁻¹ ^ q²)`, that is `ψ = φ ∘ (ξ ↦ ξ^(-q²))`, and
  the degree-zero column reads `Nm(ξ)² · (1, 6ψ(ξ), χ(ξ))`. The rank-one lemma
  `galoisField3_zero_position_rank_one_psi_eq` is the previous proof with `6·Nm_a²·Nm_b²`
  cancelled in place of `Nm_a²·Nm_b²`, so it carries the extra hypothesis
  `(6 : ZMod p) ≠ 0`.
- `Submission/GiraudinRows.lean` — `row2_zero_position_labels` identifies the unique index at
  degree zero, and `row2_zero_residue` computes the entry as `6 · Nm(ξ)² · ψ(ξ)`, replacing
  the earlier lemma that made the ordinary row-two residue vanish there.

`Submission/GiraudinLabelProbability.lean` carries the fiber bound
`nonzero_galoisField3_psi_fiber_card_le` at `r²`, unchanged in size because `ξ ↦ ξ^(-q²)` is a
bijection of the nonzero labels; `Submission/GiraudinGlobalProbability.lean` and
`Submission/GiraudinMomentApplication.lean` substitute `ψ` for `φ` and thread `5 ≤ p` (from
the standing `5 ≤ r`) through the seven declarations that now need `(6 : ZMod p) ≠ 0`. The
moment constant is therefore the same as before.

The remaining changed files carry the window constants from 218 to 180 and the target from
217 to 179, together with the literals derived from them (`654 → 540`, `651 → 537`,
`221 → 183`, `4340 → 3580`, `2170 → 1790`, `26070 → 21510`, `13035 → 10755`,
`13036 → 10756`, `6519 → 5379`, and `giraudinPrimeConstant`'s `218² → 180²`):
`Submission/GiraudinBadLifts.lean`, `GiraudinCardinality.lean`, `GiraudinCompositeLattice.lean`,
`GiraudinCompositeSmith.lean`, `GiraudinConfiguration.lean`, `GiraudinFamily.lean`,
`GiraudinFiveOne.lean`, `GiraudinLift.lean`, `GiraudinPrimeParameters.lean`,
`GiraudinSampleLaw.lean`, `GiraudinScales.lean`, `GiraudinTailTransfer.lean`,
`GiraudinTripleCount.lean`, `GiraudinValuation.lean` and `Interpolation.lean`. The entry
point `Submission.lean` states the new bound.

That is 23 files in all: `Submission.lean` and 22 under `Submission/`. Each carries an added
`Modified 2026` header line, and every pre-existing copyright and attribution line was kept —
including Röhrig's and Petersen's own modification notices, which record earlier states of
those files. `Submission/HeilbronnStatement.lean` is unchanged and byte-identical to the
verifier's statement file. `LICENSE`, `Blinov-LICENSE`, `Blinov-NOTICE`, `lakefile.toml`,
`lean-toolchain` and `lake-manifest.json` are untouched; `NOTICE` gained a dated modification
paragraph and this `README.md` was rewritten for the 180-position window.

One header line is historical. `Submission.lean` still carries Max Petersen's line
"Modified 2026 to use determinant alternation and a 218-position window", kept deliberately
as a record of the file's earlier state. The 218 there is not the window in this copy, which
is 180 positions.

## Shortening the digit window

This section is Max Petersen's explanation of his construction, with the position counts
updated for the 180-position window. The construction, the determinant alternation and the
218-position state it describes are his.

Write `V(x,y,z) = (y-x)(z-x)(z-y)`. The first two digits produce `V(x,y,z) V(x^p,y^p,z^p)`,
invariant under all permutations. Hence the six determinant terms alternate the last factor
alone. The alternating sum of `-6 X²Y` is `6 V(X,Y,Z)`. Taking `X=x^(p²)` and likewise for Y
and Z gives six times the norm of V. The cubic trace gives the original coefficient
`18 Norm(V)`.

`Submission/DigitDesign.lean` implements this monomial with three entries. The triples below
list exponent, height and signed coefficient.

| Row | Options |
| --- | --- |
| 1 | `(2,0,1)` |
| 2 | `(1,0,6)` |
| 3 | `(0,0,-1)` |

Every height is zero. `alternate_top_monomial` in `Submission/GiraudinRows.lean` proves the
alternation identity.

The target position is `4 + 5·5 + 30·5 + 0 = 179`, giving a window of 180 positions. With
`B ≍ r⁶`, `h = r B^179`, `q ≍ h⁶`, lift multiplicity `r³` and cutoff `τ ≍ B^179`, the sample
size exponent is `γ + 10755`. The saving `2γ/(γ+10755)` tends to `1/5378` as γ increases to
one.

At degree zero each row contributes exactly one term: `Nm(ξ)²` in row one, the design's own
word with sign `6` in row two, and the single explicit trace term of `row3_zero_residue` in
row three. The first two rows force all label statistics to agree, as before. Because row two
now supplies its own degree-zero entry, no control term is inserted and no exclusion
constraint is needed, so the row-two top shift can be zero; under the earlier design that
shift was 38, since the control sat at degree zero and rows one and three together reach only
`72 + 144 = 216`.

## Credits

The mathematics here is other people's work, with one change recorded above.

- **David Niedbala Giraudin** — the composite-modulus construction and the exponent,
  [hexagonmath.org/pdf/2611.00095v1](https://hexagonmath.org/pdf/2611.00095v1).
- **Max Petersen (@mvp593)** — the Lean formalization, the determinant alternation and the
  218-position window, in [mvp593/math](https://github.com/mvp593/math), branch
  `heilbronn-triangle`, commit `3c7563a3f479870bd1800a6dbfdf533b39b316f8`. His copyright line
  is carried by every file of this development.
- **André Röhrig (@AndreRoehrig)** — the 219-position window: shortest list first, reversed
  signs, shifts `0, 38, 1`, and the zero third entry at degree zero, with the proof note and
  independent arithmetic checker in
  [AndreRoehrig/optimization-constants-certificates](https://github.com/AndreRoehrig/optimization-constants-certificates),
  commit `62175c5`.
- **OpenAI** — the Lean development the `OAI.Problem355` definitions and parts of this
  encoding come from,
  [openai/math](https://github.com/openai/math/tree/4eaee87548250b2682affda7d05d947c05554bae/lean/OAI/Geometry/HeilbronnTriangle).
- **Ivan Blinov** — a coefficient bound, used in `Submission/RowCoefficientBounds.lean`; see
  `Blinov-LICENSE` and `Blinov-NOTICE`.
- **pompompur-in** — the earlier ray-partner pair-collision counting, which keeps the slab-cap
  factor in the conditional point mass and counts ray partners by residue classes
  ([verifier issue #350](https://github.com/bigospeedrun/verifier/issues/350),
  [pompompur-in/heilbronn-lean](https://github.com/pompompur-in/heilbronn-lean) commit
  `e07d0c84a2182dc6a0146a272970716b7da43f21`), and the removal of the degree-zero control term
  described above.

The verifier's parameterized `Bound` adapter and the problem statement are unchanged from
[bigospeedrun/verifier](https://github.com/bigospeedrun/verifier). All of the above is
Apache-2.0; `LICENSE` is the license text and `NOTICE` carries the attribution notices in
full, including the ones that cover earlier versions and their results.

## Rebuild

The toolchain and Mathlib revision are pinned: `lean-toolchain` is `leanprover/lean4:v4.34.1`,
and `lakefile.toml` requires Mathlib4 at revision
`d13f23b723b8a846827a245b89c10fc7d3f11612`. With those in place, run

```sh
lake exe cache get
lake build
```

The entrypoint prints the transitive axiom audit for `Race.bound`.
