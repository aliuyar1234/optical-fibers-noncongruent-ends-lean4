# Optical fibers with noncongruent ends

Ali Uyar · 27 December 2026 · [Project page](https://aliuyar.dev/math/optical-fibers-noncongruent-ends/) · [Preprint](PAPER.pdf) · [DOI](https://doi.org/10.5281/zenodo.25695875)

Two solid half-tori with offset axes meet along two disks. A ray crosses each open disk without changing direction. The exposed parts of the larger disks are annuli of area 15π. One hole is concentric and the other is offset by two units.

Almost every ray entering either annulus first exits at the other. Almost every ray starting inside escapes through an end. Both conclusions use ordinary Lebesgue measure in position and spherical area in direction. The sign of angular momentum determines the exit. A strictly increasing quantity along trajectories avoiding both ends, together with recurrence for the invariant flux, gives escape after finitely many events.

## Scope

The example addresses [Petrunin, §17](https://arxiv.org/pdf/2510.11908v3#page=10) and [MathOverflow 77519](https://mathoverflow.net/q/77519) under a reading that permits **two disjoint smooth connected reflecting components** and **annular ends**. Both ends lie in the plane y = 0. No reflecting walls meet one another. Each inner rim has a reentrant interior angle of 270°.

A regular product slicing extending to the rim is impossible, even without requiring planar slices. The questions with a single connected wall, simply connected ends, or singular slicings remain open here. Section 6 of the paper discusses perpendicular end planes and a conditional rigidity argument outside the Lean certificate.

## Reading and checking the proof

[Audit.lean](Audit.lean) contains the three public statements and their axiom reports.

| Declaration | Conclusion |
| --- | --- |
| `optical_fiber` | Geometry, first-hit dynamics, invariant flux, almost sure transmission and interior escape |
| `no_regular_end_collar` | The one-sided transverse speed at the inner rim must vanish under the stated collar hypotheses |
| `no_regular_product_slicing` | A product chart satisfying the end and wall conditions cannot have full rank at that rim |

With Lean managed by elan, run the following in the repository root.

```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake build
lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
lake env lean -DautoImplicit=false -DwarningAsError=true CheckType.lean
```

[Verification details](VERIFICATION.md) include the independent kernel replay commands. The [paper source](PAPER.tex) builds with `tectonic PAPER.tex`.

AI coding agents operated by Ali Uyar assisted with mathematical development, formalization, testing and exposition. Independent human peer review is pending. See the [MIT license](LICENSE).
