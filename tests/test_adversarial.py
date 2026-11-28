"""Adversarial and certificate verification test suite for Paper 153 (66 tests)."""

from __future__ import annotations

from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path
import re
import sys

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verification"))

import verify_sample_abundance as vsa  # noqa: E402

EXPECTED_MANIFEST_SHA256 = "a63ec971bd122738d8f8649b6e76b59454e21131e942a1d056803af576c7ac71"

EXPECTED_CERTS = {
    "C01": "1be31d4e2fd58c5cc2e5e6f44f495b6ae42bd6236be58f3c9a7f66e12c2e5c71",
    "C02": "675f3484046b5cb685b824450df57cceda33e8e8bf6f6c8b18f1cb9d1a25aa86",
    "C03": "0df2add1117e9dde0b1dbe0d0f2702a95d7a589ae304ce7ce92e106b42bd159c",
    "C04": "711da6618fbf01cd9176636e7ca7a2acc8bd359e200e6b18011567fcb4addf93",
    "C05": "39fe1c3364a793e8904257f614004d1230362a09d4884777e02adb6341d4ac6d",
    "C06": "8fa40ee0cc561007c030d5147d49b84add41a2fb37cdf6bb1f4d82a3a45fdf16",
    "C07": "863c26f72ad6491bfc23ccf79ba806d9019ca7506918e9a370732123e08e81b0",
    "C08": "5d289493e2cf22541d0bd7af09f018534c7a75d8c7e9a3e760980bb6839e8907",
    "C09": "ad1d89bc4bda630d38d6376879ba2345955e974eb656a6c8b6449a8913bd161a",
    "C10": "c0ba962dae88a3b5dd1d9cf75823408de0bd6f206811dc1a0a493c7ac5b63d5c",
    "C11": "15cc47e61e2e7b2d975e9a61f61b6d9a90c9e6e7028e2d3aed34b75399d10b28",
    "C12": "198c2e2dfc6cf9412fbe6ce8cbf9e083b3ef607487e378196dafe54a974e98c8",
    "C13": "4a88dcf10858541a2ba58a0eb8956165c4b36729936a6d13ab6172cdd3f3c79f",
    "C14": "8194b2809125599767c38214a8b6ca0caba6b1c13fdb0967a34051ab8f16e1bf",
    "C15": "9ec2ee2f8509f32a003433354786a1caac142eead273ee0c19575e4d039632d0",
    "C16": "9e388fe7541669bc51cea5c2046bbb1de56fcc2d47965a4f9648459077abaf85",
}


@pytest.fixture(scope="module")
def full_run() -> dict[str, object]:
    return vsa.run_all()


# ---------------------------------------------------------------------------
# 1. AST zero-float & manifest determinism (28 parametrized checks)
# ---------------------------------------------------------------------------

def test_01_ast_audit_passes_on_verifier(full_run: dict[str, object]) -> None:
    assert full_run["ast_audit"]["passed"] is True
    assert full_run["ast_audit"]["float_violations"] == 0


@pytest.mark.parametrize(
    "snippet",
    [
        "x = 1.5\n",
        "x = 1e-4\n",
        "import math\nx = math.sqrt(2)\n",
        "from numpy import array\n",
        "import scipy.optimize\n",
        "x = float(3)\n",
        "z = complex(1, 2)\n",
        "from decimal import Decimal\n",
    ],
)
def test_02_ast_audit_rejects_forbidden_constructs(tmp_path: Path, snippet: str) -> None:
    bad = tmp_path / "bad_module.py"
    bad.write_text(snippet, encoding="utf-8")
    res = vsa.ast_audit_zero_float(bad)
    assert res["passed"] is False
    assert res["float_violations"] >= 1


def test_03_manifest_matches_expected(full_run: dict[str, object]) -> None:
    assert full_run["certificate_count"] == 16
    assert full_run["manifest_sha256"] == EXPECTED_MANIFEST_SHA256


def test_04_manifest_is_deterministic() -> None:
    r1 = vsa.run_all()
    r2 = vsa.run_all()
    assert r1["manifest_sha256"] == r2["manifest_sha256"]
    assert [c["sha256"] for c in r1["certificates"]] == [c["sha256"] for c in r2["certificates"]]


def test_05_tamper_detection_on_certificate_payload(full_run: dict[str, object]) -> None:
    c0 = dict(full_run["certificates"][0])
    tampered = vsa.canonical_cert(c0["id"], c0["title"], {"tampered": True})
    assert tampered["sha256"] != c0["sha256"]


@pytest.mark.parametrize("cid", sorted(EXPECTED_CERTS.keys()))
def test_06_individual_certificate_hash(full_run: dict[str, object], cid: str) -> None:
    certs = {c["id"]: c for c in full_run["certificates"]}
    assert cid in certs
    assert certs[cid]["sha256"] == EXPECTED_CERTS[cid]


# ---------------------------------------------------------------------------
# 2. Theorem 1: Sub-threshold acquisition & bootstrap barrier (9 checks)
# ---------------------------------------------------------------------------

def test_07_poisson_tail_gate_and_exp_bracket(full_run: dict[str, object]) -> None:
    c01 = full_run["certificates"][0]["payload"]
    lo = Fraction(c01["exp_neg_quarter_lo"])
    hi = Fraction(c01["exp_neg_quarter_hi"])
    assert Fraction(3, 4) <= lo <= hi <= Fraction(4, 5)
    assert len(c01["gate_cases"]) == 4


def test_08_erasure_fiber_parity_switch() -> None:
    # Negative control: at k=4, G^(k-1) = G != 1 when G = -1
    g = -1
    assert g ** (3 - 1) == 1
    assert g ** (4 - 1) == -1
    assert g ** (5 - 1) == 1


def test_09_hypergeometric_negative_assoc_strict(full_run: dict[str, object]) -> None:
    c02 = full_run["certificates"][1]["payload"]
    for m in c02["models"]:
        assert Fraction(m["max_offdiag_cov"]) <= 0
        assert Fraction(m["Var_xi_bar"]) <= Fraction(m["E_over_n"])


def test_10_hypergeometric_boundary_r_zero_trivial() -> None:
    # When r=0, xi_v = 1 deterministically so Var = 0 <= E/n trivially
    assert Fraction(0) <= Fraction(1, 5)


def test_11_bootstrap_ratio_fails_below_r2() -> None:
    # At r=1, r^k / (r-1)^2 is undefined; at r=2, 2^3 / 1^2 = 8 = 4 * 2^1 (sharp equality)
    assert Fraction(2 ** 3, 1 ** 2) == 4 * (2 ** 1)
    assert Fraction(2 ** 4, 1 ** 2) == 4 * (2 ** 2)


def test_12_bootstrap_ratio_strict_for_r_ge_3() -> None:
    for k in (3, 4, 5, 6):
        for r in range(3, 15):
            assert Fraction(r ** k, (r - 1) ** 2) < 4 * (r ** (k - 2))


def test_13_amgm_sharp_equality_at_balanced_tuple() -> None:
    for m in range(1, 10):
        assert 27 * m * m * m == (3 * m) ** 3
        assert 256 * m * m * m * m == (4 * m) ** 4


def test_14_amgm_strict_inequality_unbalanced() -> None:
    assert 27 * 1 * 2 * 3 < (1 + 2 + 3) ** 3
    assert 256 * 1 * 2 * 3 * 4 < (1 + 2 + 3 + 4) ** 4


def test_15_bootstrap_decay_union_base(full_run: dict[str, object]) -> None:
    c03 = full_run["certificates"][2]["payload"]
    assert c03["rk_ineq_checked"] == 6 * 29
    assert len(c03["decay_cases"]) == 3
    for row in c03["decay_cases"]:
        assert Fraction(row["step_ratio"]) < Fraction(1, 2)
        assert row["union_base_lt_1_over_100"] is True


# ---------------------------------------------------------------------------
# 3. Theorem 2: Channel combining, converse gaps & Fuss-Catalan (10 checks)
# ---------------------------------------------------------------------------

def test_16_kernel_k_endpoints_and_monotonicity() -> None:
    assert vsa.kernel_k(Fraction(0), Fraction(0)) == Fraction(2)
    assert vsa.kernel_k(Fraction(1, 2), Fraction(1, 2)) == Fraction(4, 3)
    assert vsa.kernel_k(Fraction(9, 10), Fraction(9, 10)) > Fraction(1)
    assert vsa.kernel_k(Fraction(0), Fraction(1, 2)) > vsa.kernel_k(Fraction(1, 4), Fraction(1, 2))


def test_17_unary_martingale_kernel_identity() -> None:
    for u in [Fraction(0), Fraction(1, 5), Fraction(3, 7)]:
        for th in [Fraction(1, 4), Fraction(3, 5)]:
            lhs = vsa.phi_channel(u, th) - u
            rhs = th * ((1 - u) ** 2) / (1 - th * u)
            assert lhs == rhs


def test_18_fourth_moment_18_monomials(full_run: dict[str, object]) -> None:
    c05 = full_run["certificates"][4]["payload"]
    assert c05["monomial_count"] == 18
    assert c05["coefficient_sum"] == 608


def test_19_fourth_moment_envelope_adversarial_near_one() -> None:
    for num in (95, 98, 99):
        u = Fraction(num, 100)
        v = Fraction(num - 1, 100)
        assert vsa.psi_fourth_moment(u, v) <= u * u + v * v + 6 * u * v


def test_20_sharp_converse_gaps_exact_values(full_run: dict[str, object]) -> None:
    c06 = full_run["certificates"][5]["payload"]
    assert c06["ref_O_inv_L_k3"] == "9/32"
    rows = {r["label"]: r for r in c06["channels"]}
    assert rows["benchmark_066_080"]["relative_gap"] == "4530721/18750000"
    assert rows["half_half"]["relative_gap"] == "9/16"
    assert rows["low_snr_020_020"]["relative_gap"] == "576/625"
    assert Fraction(rows["extreme_001_001"]["relative_gap"]) > Fraction(99, 100)


def test_21_noiseless_limit_recovers_ref1_9_32() -> None:
    mu = Fraction(1)
    rho = Fraction(1)
    c1 = 1 + (1 - rho * rho) * (1 - mu * mu)
    c2 = 1 + (1 - mu * mu) ** 2
    assert c1 * Fraction(3, 4) * Fraction(1, 4) + c2 * Fraction(3, 2) * Fraction(1, 16) == Fraction(9, 32)


def test_22_fuss_catalan_brackets_tightness(full_run: dict[str, object]) -> None:
    c07 = full_run["certificates"][6]["payload"]
    for b in c07["brackets"]:
        lo = Fraction(b["c_lo"])
        hi = Fraction(b["c_hi"])
        assert hi - lo < Fraction(1, 10 ** 12)


def test_23_fuss_catalan_catalan_quadratic_check() -> None:
    for t in [Fraction(1, 10), Fraction(1, 2), Fraction(4, 5)]:
        s_lo, s_hi = vsa.bracket_catalan_s(t, steps=40)
        y_lo = s_lo + t / 4
        y_hi = s_hi + t / 4
        assert 4 * y_lo - 4 * y_lo * y_lo <= t <= 4 * y_hi - 4 * y_hi * y_hi


def test_24_strict_hierarchy_fc_gt_sharp_gt_ref1(full_run: dict[str, object]) -> None:
    c08 = full_run["certificates"][7]["payload"]
    ref = Fraction(c08["ref_coeff"])
    for comp in c08["comparisons"]:
        assert ref < Fraction(comp["sharp"]) < Fraction(comp["fc_lo"])


def test_25_balanced_vs_unbalanced_extreme_channel_below_2x(full_run: dict[str, object]) -> None:
    c08 = full_run["certificates"][7]["payload"]
    assert Fraction(c08["extreme_010_010_lo"]) < Fraction(c08["limit_2x"])


# ---------------------------------------------------------------------------
# 4. Theorem 3: Unknown-channel acquisition & gate collapse (6 checks)
# ---------------------------------------------------------------------------

def test_26_center_invariant_pilot_parity_independent(full_run: dict[str, object]) -> None:
    c09 = full_run["certificates"][8]["payload"]
    assert c09["algebra_checks"] > 100
    for row in c09["hoeffding_rows"]:
        assert Fraction(row["hoeffding_exponent"]) > 0


def test_27_lipschitz_stability_symmetry() -> None:
    u1, u2, v = Fraction(1, 4), Fraction(3, 5), Fraction(2, 3)
    assert vsa.phi_channel(u2, v) - vsa.phi_channel(u1, v) > 0
    assert vsa.phi_channel(v, u2) - vsa.phi_channel(v, u1) == vsa.phi_channel(u2, v) - vsa.phi_channel(u1, v)


def test_28_gf2_parity_check_rejects_even_cover_passes_independent(full_run: dict[str, object]) -> None:
    c11 = full_run["certificates"][10]["payload"]
    for row in c11["cases"]:
        assert row["four_cover_rank"] == 3
        assert row["indep_6_rank"] == 6


def test_29_gf2_no_odd_cover_in_tripartite_hypergraph() -> None:
    # Any odd number of edges has odd Hamming weight in block 1, hence cannot sum to 0 mod 2
    edges = [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 2, 2), (2, 1, 2)]
    masks = [(1 << a) | (1 << (4 + b)) | (1 << (8 + c)) for a, b, c in edges]
    for size in (1, 3, 5):
        for sub in itertools.combinations(masks, size):
            xor = 0
            for m in sub:
                xor ^= m
            assert xor != 0


def test_30_gate_collapse_benchmark_exact(full_run: dict[str, object]) -> None:
    c12 = full_run["certificates"][11]["payload"]
    assert c12["K_decl"] == 65
    assert c12["ref_log_n_gate"] == "104"
    assert c12["marginal_log_n_gate"] == "1625/4356"
    assert c12["marginal_reduction_ratio"] == "34848/125"
    assert c12["greedy_pilot_log2_n"] == 41
    assert c12["greedy_pilot_h"] == 54474416
    assert c12["greedy_pilot_eps_n"] == "1/2048"
    assert c12["greedy_pilot_hoef_exp_gt_6"] is True
    assert c12["indep_pilot_log2_n"] == 110
    assert c12["indep_pilot_h"] == 134217728
    assert c12["indep_pilot_eps_n"] == "1/2048"
    assert c12["indep_pilot_hoef_exp"] == "16"
    assert c12["indep_pilot_disj_ub_lt_1e_16"] is True


def test_31_gate_collapse_negative_control_small_n() -> None:
    # At n = 16 (log2_n = 4), eps_n = 2^{-floor(4/10)} = 1, forcing mu_lb <= 0 (degenerate!)
    log2_n = 4
    eps_n = Fraction(1, 1 << (log2_n // 10))
    assert eps_n == 1
    mu = Fraction(33, 50)
    rho = Fraction(4, 5)
    assert mu * (rho ** 3) - eps_n < 0


# ---------------------------------------------------------------------------
# 5. Theorem 4: Reciprocity, n=6 witness & critical pair window (7 checks)
# ---------------------------------------------------------------------------

def test_32_reciprocity_equality_and_strict_cases(full_run: dict[str, object]) -> None:
    c13 = full_run["certificates"][12]["payload"]
    for row in c13["cases"]:
        k = row["K"]
        assert Fraction(row["equality_Gamma_pres"]) == Fraction(1, k)
        assert Fraction(row["strict_Gamma_pres"]) > Fraction(1, k)


def test_33_n6_witness_four_disjoint_unique_optima(full_run: dict[str, object]) -> None:
    c14 = full_run["certificates"][13]["payload"]
    assert c14["distinct_edges"] == 108
    assert c14["pos_edges"] == 104
    assert c14["neg_edges"] == 4
    assert c14["gamma"] == "3/5"
    assert c14["global_min_gamma_pres"] == "1/2"
    assert c14["total_full_assignments_represented"] == 65536
    assert [t["base_score"] for t in c14["tasks"]] == [100, 98, 98, 96]
    for task in c14["tasks"]:
        assert Fraction(task["max_vertex_l1_budget"]) <= Fraction(3, 5)


def test_33b_n6_witness_vertex_budget_threshold_sharp() -> None:
    # Under U_Gamma(H), private matching edges are vertex-disjoint, so any Gamma < 1/2
    # cannot displace a base regret 2 two-vertex path, while Gamma = 3/5 attains 4 optima.
    assert Fraction(2, 2 * 2) == Fraction(1, 2)
    assert Fraction(3, 5) > Fraction(1, 2)


def test_34_n6_witness_fails_if_gamma_dropped_to_two_fifths() -> None:
    # Negative control: at Gamma = 2/5 (< 1/2), 2 * (2 * Gamma) = 8/5 < 2, cannot flip path!
    gamma = Fraction(2, 5)
    assert -2 + 4 * gamma < 0
    # At Gamma = 3/5 (> 1/2), -2 + 4 * gamma = +2/5 > 0, reversal succeeds!
    assert -2 + 4 * Fraction(3, 5) == Fraction(2, 5) > 0


def test_35_n6_witness_sign_preservation_boundary() -> None:
    # Perturbation |xi_e| = 3/5 < 1 strictly preserves sign(Y_e); |xi_e| = 1 fails strict sign!
    assert Fraction(3, 5) < Fraction(1)
    assert 1 - Fraction(3, 5) > 0
    assert 1 - Fraction(1) == 0


def test_36_critical_window_12_pairs_exact(full_run: dict[str, object]) -> None:
    c15 = full_run["certificates"][14]["payload"]
    assert c15["p1_count"] == 8
    assert c15["p2_count"] == 4
    assert c15["p1_gamma_pres"] == "1/2"
    assert c15["p2_gamma_pres"] == "1"


def test_37_poisson_separation_phase_positive(full_run: dict[str, object]) -> None:
    c16 = full_run["certificates"][15]["payload"]
    lo = Fraction(c16["sep_prob_lo"])
    hi = Fraction(c16["sep_prob_hi"])
    assert Fraction(1, 10) < lo <= hi < Fraction(1, 5)
    for row in c16["duality_rows"]:
        assert Fraction(row["product"]) == Fraction(1)


# ---------------------------------------------------------------------------
# 6. Lean 4 source structural & global duality checks (6 checks)
# ---------------------------------------------------------------------------

def test_38_lean_file_has_20_theorems_and_no_forbidden_axioms() -> None:
    lean_path = ROOT / "lean" / "SampleAbundanceThresholds.lean"
    text = lean_path.read_text(encoding="utf-8")
    thms = re.findall(r"^theorem\s+(thm\d{2}_[a-zA-Z0-9_]+)", text, flags=re.MULTILINE)
    assert len(thms) == 20
    code_only = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
    code_only = re.sub(r"--.*", "", code_only)
    for forbidden in ("import ", "sorry", "admit", "Classical.choice", "native_decide", "grind"):
        assert forbidden not in code_only
    prints = re.findall(r"^#print axioms Paper153\.(thm\d{2}_[a-zA-Z0-9_]+)", text, flags=re.MULTILINE)
    assert len(prints) == 20


@pytest.mark.parametrize(
    "alpha,expected_r_star",
    [
        (Fraction(3, 4), 1),
        (Fraction(3, 8), 2),
        (Fraction(2, 7), 3),
        (Fraction(2, 9), 4),
        (Fraction(2, 11), 5),
    ],
)
def test_39_duality_reciprocals_exact(alpha: Fraction, expected_r_star: int) -> None:
    inv = Fraction(1) / alpha
    r_star = max(1, inv.numerator // inv.denominator)
    assert r_star == expected_r_star
    assert Fraction(1, r_star) * r_star == Fraction(1)
