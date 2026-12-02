# NRRG Lean Library — Collection I

**A Lean 4 formalization of Normalized Reciprocal Rank Gain (NRRG) Theory for Information Retrieval**

How does a sequence of retrieved items get transformed into a retrieval score? What are the properties of positional weighting of the relevant and non-relevant items? How do feasibility constraints and the top-(K) inspection window affect the score? How about normalization to a common range of values? NRRG Theory studies these questions to understand how measures such as Recall, MRR, AP, nDCG, RBP, ERR, and Q-measure relate, and how to interpret score comparisons, within and between retrieval systems, within and across benchmarks. How much they tell us depends on the benchmark environment, including its relevance judgments, cutoff, and distribution of relevant items across queries. The theory therefore treats the benchmark environment itself as an object of study.

Collection I develops an initial set of mathematical foundations for answering those questions. It formalizes hit sets and reciprocal-rank weights, connects those weights to average precision, and develops results about cutoff growth, moments, variance, and calibration across benchmarks.

## How the library fits into NRRG Theory

**NRRG Theory** is the broader research program on how relevance, rank, geometry, and the evaluation cutoff interact in information retrieval. It uses the measure NRRG to study these properties and to approximate standard IR metrics. **The NRRG Lean Library** is its formal mathematics component. It expresses definitions and results as Lean declarations, with explicit hypotheses and machine-checked proofs. **Collection I** is the first audited collection in that library.

The wider project also includes a **Python library** for computing metrics and running empirical analyses, and a **planned documentation website** for reading the formal results. This repository contains the Lean package. Its proofs provide a mathematical reference for the computational and empirical work.

## What Collection I formalizes

| Area | Contents |
| --- | --- |
| **Foundations** | Hit sets, hit-order weighting, and the chain of inequalities relating reciprocal rank, average precision, and recall under the stated hypotheses. |
| **Harmonic** | Harmonic power sums and subcritical estimates used in the cutoff analysis. |
| **Cutoff** | Results for feasible, proportional, polynomial-superlinear, and superpolynomial cutoffs, including moment and variance bounds. |
| **Calibration** | Finite and asymptotic calibration results, benchmark aggregation, and the feasible benchmark partition. |

## Repository structure

The tree shows every source directory in the audited Collection I package. Counts in parentheses are the number of Lean modules directly in that directory. A directory can contain both modules and subdirectories.

```text
.
├── CITATION.cff
├── LICENSE
├── NRRG/
│   ├── Calibration/
│   │   ├── Feasible/
│   │   │   ├── Benchmark/ (17)
│   │   │   ├── Boundary/ (5)
│   │   │   ├── Capacity/ (3)
│   │   │   ├── Core/ (4)
│   │   │   ├── FixedDeficit/ (13)
│   │   │   ├── FixedSurplus/ (3)
│   │   │   ├── Harmonic/ (8)
│   │   │   ├── Inclusion/ (7)
│   │   │   ├── Refined/ (5)
│   │   │   ├── Risk/ (12)
│   │   │   ├── Subcapacity/ (5)
│   │   │   ├── Supercapacity/ (2)
│   │   │   ├── Surplus/ (32)
│   │   │   └── Uniform/ (8)
│   │   ├── Finite/ (12)
│   │   └── Proportional/ (11)
│   ├── Cutoff/
│   │   ├── Feasible/ (1)
│   │   ├── PolynomialSuperlinear/ (2)
│   │   │   ├── AP/
│   │   │   │   ├── Ceiling/ (8)
│   │   │   │   ├── Core/ (6)
│   │   │   │   ├── FourRank/ (4)
│   │   │   │   ├── HigherSupport/ (4)
│   │   │   │   ├── Logarithmic/ (9)
│   │   │   │   ├── MixedMoment/ (3)
│   │   │   │   ├── Normalized/ (7)
│   │   │   │   ├── Risk/ (24)
│   │   │   │   ├── Sampling/ (2)
│   │   │   │   ├── SecondMoment/ (26)
│   │   │   │   ├── Support/ (9)
│   │   │   │   ├── ThreeRank/ (46)
│   │   │   │   └── TwoRank/ (26)
│   │   │   ├── Core/ (2)
│   │   │   └── Principal/
│   │   │       ├── Asymptotics/ (8)
│   │   │       ├── Coefficients/ (6)
│   │   │       ├── Concentration/ (7)
│   │   │       ├── Conditional/ (4)
│   │   │       ├── Core/ (3)
│   │   │       ├── Diagonal/ (9)
│   │   │       ├── Equilibrium/ (8)
│   │   │       ├── Harmonic/ (49)
│   │   │       ├── Logarithmic/ (16)
│   │   │       ├── OffDiagonal/ (5)
│   │   │       └── Sampling/ (6)
│   │   ├── Proportional/ (7)
│   │   │   └── Reduction/ (1)
│   │   └── Superpolynomial/ (1)
│   ├── Foundations/
│   │   ├── Chain/ (6)
│   │   └── HitSet/ (1)
│   └── Harmonic/ (1)
│       └── Subcritical/ (1)
├── README.md
├── lake-manifest.json
├── lakefile.toml
└── lean-toolchain
```

## Getting started

Collection I `v1.0.0` was built with Lean `v4.37.0-rc1` and Mathlib `v4.37.0-rc1`. The toolchain is recorded in [lean-toolchain](lean-toolchain), and the exact Mathlib revision is pinned in [lake-manifest.json](lake-manifest.json).

### Build Collection I locally

Install Lean through Elan, then run `lake build` from the root of the cloned or extracted Collection I project.

[Elan installation instructions](https://github.com/leanprover/elan)

### Add Collection I to an existing Lean project

In a project using the compatible Lean toolchain, add this to your `lakefile.toml`:

```toml
[[require]]
name = "NRRG"
git = "https://github.com/NRRG-IR/lean-library.git"
rev = "v1.0.0"
```

From your project's root, run `lake update NRRG` and then `lake build`.

### Import the modules you need

For either setup, add the import at the top of your Lean file. For example, to work with hit sets:

```lean
import NRRG.Foundations.HitSet.Core
```

For proportional-cutoff moments, import `NRRG.Cutoff.Proportional.Moments`. For the benchmark partition development, import `NRRG.Calibration.Feasible.Benchmark.Partition`. The benchmark partition module and its transitive imports cover 456 of Collection I’s 465 modules. Lake’s configured default targets collectively cover all 465.

## Release verification

The reviewed Collection I baseline was extracted from its ZIP and rebuilt with the pinned dependencies. Lake completed 19,701 jobs with zero warnings or errors, and the documented imports passed individually. The internal audit records the source inventory, declaration and axiom checks, architecture decisions, and final rebuild. The GitHub release identifies the public release commit and provides the ZIP and its SHA-256 checksum.

## Cite this work

If you use Collection I in a publication, please cite the version you used. See [CITATION.cff](CITATION.cff) for machine-readable citation metadata.

> Russo, Filipe Albuquerque Ito. (2026). *NRRG Lean Library — Collection I* (Version 1.0.0) [Computer software]. Zenodo. https://doi.org/10.5281/zenodo.24755319

## Contact

For questions about NRRG Theory or Collection I, contact **Filipe Albuquerque Ito Russo** at `filipe.russo@alumni.usp.br`.

## About the author

**Filipe Albuquerque Ito Russo** develops NRRG Theory and its Lean formalization. His background in mathematics and data science informs the project’s combination of mathematical analysis, formal proof, and empirical evaluation of information retrieval systems.

## License

The NRRG Lean Library — Collection I is released under the [MIT License](LICENSE). It depends on [Mathlib](https://github.com/leanprover-community/mathlib4), which is licensed under [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).