# Quantum Dilaton Special Series Vol. II - Lean 4.36.0 Formal Verification Archive

Mathlib-free **Lean 4.36.0 / Lake 5.0.0** (`QdVol2Core + QdVol2Audit`) standalone
formal verification archive for **Quantum Dilaton Special Series - Volume II**
(*All-Genus Eynard--Orantin Recursion and Multi-Interval Quantum Extremal
Surface Bifurcations in Double-Double Precision*, `v1.5-Dilaton-Cleared`):

- **Preprint DOI:** `10.5281/zenodo.24681509`
- **Companion Software DOI:** `10.5281/zenodo.24768834`
- **Archive Role:** Standalone Lean 4.36.0 verification repository
  (minted as its own Zenodo archive alongside Applied Purist Vols. I--VIII
  and QD Special Vol. I).
- **Kernel Audit:** `31 / 31 KERNEL_ONLY` (`0 sorry`, `0 SAT_LRAT_CERT`,
  `0 native_decide`).

## Modules

- **`QdVol2Core.DoubleDoubleEft` (`IVV-QD2-01`):** Exact `knuthTwoSum_exact`,
  `fastTwoSum_exact`, `dekkerTwoProd_exact` (`twoSum_exact`, `twoProd_exact`),
  Veltkamp split `S = 2^27 + 1` reconstruction, `dd_perturbation_cancellation_exact`,
  `ddExp` `m = 6` secondary-scaling remainder (`|r'|^11 / 11! < 3.1e-33 < 2^-106`),
  and `> 69`-bit retention (`52` extra guaranteed bits) under conformal
  metric magnification `M_rho ~ 7.4943e10`.
- **`QdVol2Core.MultiQesMonogamy` (`IVV-QD2-02`):** Exact rational cross-ratio
  `eta = 3/8 < 1/2`, strict 4-saddle hierarchy (`22.8818 < 24.8327 < 28.9143 < 32.6186`),
  replica progression `alpha_n = (n + 1)c / 24`, symbolic MI superadditivity &
  RT cut gluing (`I_3(A:B:C) <= 0`), and 26-step discrete trajectory check.
- **`QdVol2Core.QesBifurcationMorse` (`IVV-QD2-04`):** Universal 2x2 Sylvester
  quadratic-form proofs for Morse index `0` (`tr(H) > 0 && det(H) > 0 => Q_H > 0`)
  and Morse index `1` (`det(H) < 0 =>` indefinite saddle witnesses), threshold
  bracketing `t_11 < t_0 = 3/2 < t_12 = 1.5069`, sampled nucleation eigenvalues,
  and strict barrier decay `B(t) > 0` across all 18 post-nucleation steps.
- **`QdVol2Core.MirzakhaniWpAndEo` (`IVV-QD2-03` & `IVV-QD2-04`):** Exact
  Mirzakhani rational denominators (`1/12`, `1/4`, `29/276480`, `9292841/4082400`),
  rigorous cross-multiplied pi-enclosure volume hierarchy
  `0 < V_{1,1}(0) < W_{2,1} < C_{3,1}*V_{3,1}(0) < V_{1,2}(0,0) < V_{3,1}(0)`,
  `|Aut| = 2` SSS parity & EO invariance (`lambda_x * lambda_y = 1`),
  diagonal double-trumpet `Z_{conn,2}(beta,beta) = 1/(4*pi) in (0.07957, 0.07958)`,
  and KdV rational prefactors `W_{g,n}^{EO}`.
- **`QdVol2Audit`:** Lake executable writing `generated/proof-manifest.json`
  (`KERNEL_ONLY`, `0 sorry`, `0 SAT_LRAT_CERT`, `0 native_decide`).

## Formal Scope (Strict Scope Boundary)

- **Proven in Mathlib-Free Lean 4.36.0 (`KERNEL_ONLY`):** Discrete,
  cleared-denominator algebraic identities, EFT `TwoSum`/`TwoProd`/Veltkamp
  split reconstruction, `ddExp` `m = 6` Taylor remainder & bit-margin bounds,
  exact rational cross-ratio `eta = 3/8`, strict 4-saddle ordering, symbolic
  `I_3 <= 0` monogamy from MI superadditivity / RT cut gluing & 26-step check,
  universal 2x2 Sylvester Morse index `0`/`1` quadratic-form theorems,
  nucleation threshold bracketing, strict barrier decay, exact Mirzakhani
  rational denominators, pi-enclosure WP volume ordering, and diagonal
  double-trumpet identity.
- **Outside Lean Scope (Verified Classically & Numerically):** Continuous JT
  dilaton PDEs and implicit floating-point Newton Keller-Box iterations,
  CFT replica path integrals, continuous pitchfork ODE bifurcation dynamics,
  Mirzakhani Weil-Petersson integration over moduli spaces, Borel-damped
  higher-genus / Airy-Wronskian spectral asymptotics, and TypeScript IV&V
  runtime gates (`4/4` GREEN).

> **OPSEC / IP Governance:** Public CC-BY-4.0 formal verification artifacts
> only; proprietary production applets and `TMD-Hash` permutation/NUMS scripts
> remain strictly excluded.

## Build & Verify

    lake build && lake exe qd_vol2_audit
# QD-Special-Vol2-Lean-Verification
