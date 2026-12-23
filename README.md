# HLTH-20159: Lean 4 Mathematical Model Formalization for HLTH-20159: hlth-20159-social-isolation-lean4

[![Verify Lean 4](https://github.com/sntntHb/hlth-20159-social-isolation-lean4/actions/workflows/verify-lean4.yml/badge.svg)](https://github.com/sntntHb/hlth-20159-social-isolation-lean4/actions/workflows/verify-lean4.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25467695.svg)](https://doi.org/10.5281/zenodo.25467695)

Machine-checked, standalone **Lean 4** (`leanprover/lean4:v4.36.0`, zero external dependencies, `Init`-only) resolution of the core mathematical and epidemiological policy questions in **HLTH-20159** (Suzanne Brown, E. A. Casey, Sandra E. Crewe, Melanie Gironda, Carrie Johnson, James Lubben, Michelle Munson, and Erika Sabbath, *"Policy Recommendations for Meeting the Grand Challenge to Eradicate Social Isolation"*, Grand Challenges for Social Work Initiative Policy Brief No. 5, American Academy of Social Work & Social Welfare, 2016; OpenAlex `W2779152897`).

## Social-Medicine & Public-Health Motivation

Social isolation carries mortality risk comparable to smoking and obesity, yet remains systematically under-detected by conventional outreach. Brown et al. (2016) identify four foundational policy and methodological challenges:

1. **Population-level mortality burden:** How does isolation prevalence translate into Population Attributable Fraction (PAF), and why do marginal mortality reductions accelerate as prevalence approaches zero?
2. **Screening bias & invisible isolation:** Why do peer-referral and community-network recruitment systematically miss socially isolated individuals, necessitating universal primary-care screening?
3. **Endemic isolation traps:** When does social-withdrawal contagion lock a community into a self-sustaining endemic isolation equilibrium, and what minimum social-prescribing boost breaks it?
4. **Multi-channel budget allocation:** How should public-health funding be split between clinical social prescribing and community/digital civic infrastructure under diminishing returns?

## Main Formalized Theorems (`SocialIsolationResolution.lean`)

All theorems are proved over an arbitrary linearly ordered field `K` (plus exact rational witnesses over `RatQ`), with zero `sorry`, zero `admit`, zero custom `axiom`, and zero `native_decide`.

| # | Lean 4 Theorem | Mathematical Statement & Public-Health Meaning |
|---|---|---|
| **1** | `isolation_paf_strictly_monotone_prev`, `isolation_paf_halving_nonlinear`, `isolation_smoking_paf_witness` | Proves Levin's $\mathrm{PAF}(p, RR) = \frac{p(RR-1)}{1+p(RR-1)} \in (0,1)$ is strictly increasing in prevalence $p$ and relative risk $RR$, and satisfies $\mathrm{PAF}(p/2, RR) > \frac{1}{2}\mathrm{PAF}(p, RR)$ (strictly concave returns — driving prevalence toward zero yields increasing marginal PAF gains). Includes an exact rational Holt-Lunstad benchmark witness comparing isolation ($p=1/4, RR=29/20$) vs. smoking ($p_s=3/20, RR_s=7/4$). |
| **2** | `friendship_paradox_exact_excess`, `peer_referral_underdetects_isolated` | Proves the exact two-stratum Friendship Paradox excess $\bar{d}_{\mathrm{friend}} - \bar{d} = \frac{n_1 n_2 (d_2 - d_1)^2}{(n_1+n_2)(n_1 d_1 + n_2 d_2)} > 0$, and proves that peer-referral sampling strictly under-detects isolated individuals ($d_1 / \bar{d} < 1$), formally justifying universal clinical screening. |
| **3** | `isolation_contagion_subcritical_eradication`, `isolation_contagion_endemic_trap`, `social_prescribing_escape_threshold` | For isolation-contagion drift $f(p) = \kappa p(1-p) - \gamma p$, proves global eradication ($f(p) < 0$ on $(0,1]$) when $\kappa \le \gamma$, a globally attracting endemic trap $p^* = 1 - \gamma/\kappa \in (0,1)$ when $\kappa > \gamma$, and the exact social-prescribing escape threshold $v \ge \kappa/\gamma - 1$. |
| **4** | `multichannel_isolation_sos_optimum`, `integrated_beats_uniform_split` | Proves via exact SOS identity $\left(\frac{a^2}{x_1} + \frac{b^2}{x_2}\right) - \frac{(a+b)^2}{B} = \frac{(a x_2 - b x_1)^2}{B x_1 x_2} \ge 0$ on $x_1 + x_2 = B > 0$ that proportional multi-channel investment $x_1^* = \frac{a}{a+b}B,\; x_2^* = \frac{b}{a+b}B$ uniquely minimizes residual isolation risk, strictly beating uniform 50/50 funding whenever $a \neq b$ by $\frac{(a-b)^2}{B} > 0$. |

## Verification

### 1. Lean 4 Kernel Verification (Zero External Dependencies)
```bash
lean --version   # leanprover/lean4:v4.36.0
lean SocialIsolationResolution.lean
```

### 2. Independent Python Verification Suite (Pure Stdlib)
```bash
python3 verify_all.py
```

## Files
- `SocialIsolationResolution.lean`: Standalone zero-import Lean 4.36.0 formalization (`HLTH20159` namespace).
- `verify_all.py`: Independent randomized and exact-rational verification suite.

## Citation

- **Version DOI (v1.0.1):** [10.5281/zenodo.25467695](https://doi.org/10.5281/zenodo.25467695)
- **Concept DOI (all versions):** [10.5281/zenodo.25467694](https://doi.org/10.5281/zenodo.25467694)
- **Zenodo Record:** https://zenodo.org/records/25467695

## Scope & Limitations

This repository provides a standalone Lean 4 (`v4.36.0`, `Init`-only) formalization of a theoretical mathematical model inspired by the cited literature. The machine-checked proofs establish properties of the formal mathematical model itself and **do not claim to resolve the underlying empirical, clinical, epidemiological, or public-health policy open problems** discussed in the referenced work.
