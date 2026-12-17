#!/usr/bin/env python3
"""Independent verification suite for HLTH-20159: Eradicate Social Isolation."""

from fractions import Fraction
import random
import sys


def paf(p: Fraction, rr: Fraction) -> Fraction:
    return (p * (rr - 1)) / (1 + p * (rr - 1))


def test_theorem_1():
    rng = random.Random(2015901)
    for _ in range(5000):
        p1 = Fraction(rng.randint(1, 45), 100)
        p2 = p1 + Fraction(rng.randint(1, 50), 100)
        rr = Fraction(rng.randint(105, 400), 100)
        v1 = paf(p1, rr)
        v2 = paf(p2, rr)
        assert 0 < v1 < v2 < 1
        # Halving prevalence reduces PAF strictly less than half
        vhalf = paf(p1 / 2, rr)
        assert vhalf > v1 / 2
    # Exact Holt-Lunstad rational witness
    p_iso, rr_iso = Fraction(1, 4), Fraction(29, 20)
    p_smk, rr_smk = Fraction(3, 20), Fraction(7, 4)
    assert paf(p_iso, rr_iso) == Fraction(9, 89)
    assert paf(p_smk, rr_smk) == Fraction(9, 89)
    print("[PASS] Theorem 1 (5,000 random PAF trials + exact isolation vs. smoking witness PAF = 9/89)")


def test_theorem_2():
    rng = random.Random(2015902)
    for _ in range(5000):
        n1 = Fraction(rng.randint(1, 500))
        n2 = Fraction(rng.randint(1, 500))
        d1 = Fraction(rng.randint(0, 10))
        d2 = d1 + Fraction(rng.randint(1, 30))
        d_bar = (n1 * d1 + n2 * d2) / (n1 + n2)
        d_friend = (n1 * d1 * d1 + n2 * d2 * d2) / (n1 * d1 + n2 * d2)
        expected_excess = (n1 * n2 * (d2 - d1) ** 2) / ((n1 + n2) * (n1 * d1 + n2 * d2))
        assert d_friend - d_bar == expected_excess
        assert expected_excess > 0
        # Peer-referral under-detection of isolated stratum
        assert d1 / d_bar < 1
    print("[PASS] Theorem 2 (5,000 random 2-stratum networks: exact Friendship Paradox excess & referral under-detection)")


def test_theorem_3():
    rng = random.Random(2015903)
    for _ in range(5000):
        gamma = Fraction(rng.randint(1, 100), 100)
        # Subcritical case
        kappa_sub = gamma * Fraction(rng.randint(1, 100), 100)
        p = Fraction(rng.randint(1, 100), 100)
        assert kappa_sub * p * (1 - p) - gamma * p < 0
        # Supercritical endemic trap case
        kappa_sup = gamma + Fraction(rng.randint(1, 200), 100)
        p_star = 1 - gamma / kappa_sup
        assert 0 < p_star < 1
        assert kappa_sup * p_star * (1 - p_star) - gamma * p_star == 0
        p_lo = p_star * Fraction(rng.randint(1, 99), 100)
        p_hi = p_star + (1 - p_star) * Fraction(rng.randint(1, 99), 100)
        assert kappa_sup * p_lo * (1 - p_lo) - gamma * p_lo > 0
        assert kappa_sup * p_hi * (1 - p_hi) - gamma * p_hi < 0
        # Social prescribing escape threshold v >= kappa/gamma - 1
        v_esc = kappa_sup / gamma - 1
        assert kappa_sup <= gamma * (1 + v_esc)
    print("[PASS] Theorem 3 (5,000 random contagion trials: subcritical eradication, endemic trap p*, escape threshold)")


def test_theorem_4():
    rng = random.Random(2015904)
    for _ in range(5000):
        a = Fraction(rng.randint(1, 50), 10)
        b = Fraction(rng.randint(1, 50), 10)
        B = Fraction(rng.randint(10, 500), 10)
        x1 = B * Fraction(rng.randint(1, 99), 100)
        x2 = B - x1
        risk = a * a / x1 + b * b / x2
        opt = (a + b) ** 2 / B
        sos = (a * x2 - b * x1) ** 2 / (B * x1 * x2)
        assert risk - opt == sos
        assert sos >= 0
        # Uniform split vs optimal when a != b
        if a != b:
            unif = a * a / (B / 2) + b * b / (B / 2)
            assert unif - opt == (a - b) ** 2 / B
            assert unif > opt
    print("[PASS] Theorem 4 (5,000 random budget allocations: exact SOS optimality & dominance over 50/50 split)")


if __name__ == "__main__":
    test_theorem_1()
    test_theorem_2()
    test_theorem_3()
    test_theorem_4()
    print("\nALL FOUR HLTH-20159 THEOREMS VERIFIED SUCCESSFULLY (EXIT 0).")
    sys.exit(0)
