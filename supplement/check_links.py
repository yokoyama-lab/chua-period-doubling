"""Check cross-file consistency of saved evidence. Does not solve any ODE."""
from fractions import Fraction as Q
import json
from pathlib import Path

from assemble_primary import candidate, digest, CHUNKS, ANCHORS

BASE = Path(__file__).resolve().parent


def read(name):
    return json.loads((BASE / (name + ".json")).read_text())


def check(condition, item):
    if not condition:
        raise ValueError(item)


def main():
    branch = read("primary_full_certificate")
    check(branch["status"] == "complete" and list(map(Q, branch["range"])) ==
          [15, Q("15.3")], "primary range")
    endpoint = None
    total = 0
    for i, row in zip(CHUNKS, branch["chunks"], strict=True):
        path = BASE / f"continuation/full/chunk-{i}.json"
        left, right, count = candidate(path, i)
        info = row["summary"]
        check(i == row["chunk"] and row["candidate_sha256"] == digest(path)
              and row["exit_code"] == 0 and row["status"] == "complete"
              and count == row["candidate_intervals"] == info["intervals"]
              and set(info["included_anchors"]) == ANCHORS.get(i, set())
              and list(map(Q, info["range"])) == [Q(i, 40), Q(i+1, 40)]
              and 0 <= Q(info["contraction_upper"]) < 1, path)
        check(endpoint is None or endpoint == left, i)
        total += count
        endpoint = right
    check(total == branch["replayed_intervals"] == branch["candidate_intervals"] == 193,
          "primary count")
    flip = read("flip_certificate")
    l, r = map(Q, flip["critical_gain"])
    check(Q("15.282030849094") <= l <= r <= Q("15.282030849095"), "gain")
    for name in ("period", "spectrum"):
        rec = read(f"primary_{name}_certificate")
        check(rec["status"] == "complete" and rec["quantity"] == name and
              rec["range"] == branch["range"] and not rec["unresolved"] and
              not rec["counterexamples"] and rec["candidate_slabs_executed"] == total
              and rec["source_branch_sha256"] == digest(BASE/"primary_full_certificate.json"), name)
        if name == "spectrum":
            a, b = map(Q, rec["critical_window"])
            check(a < l <= r < b and Q(rec["G_prime"][1]) < 0
                  and min(Q(rec[k]) for k in ("left_G_lower", "right_minus_G_lower")) > 0, name)
        else:
            check(Q(rec["T_prime"][0]) > 0, name)
    bridge = read("doubled_bridge_certificate")
    check(bridge["status"] == "bridge_certified" and bridge["anchors_attached"]
          and not bridge["missing"] and bridge["certified_slabs"] == bridge["slabs"] == 192
          and Q(bridge["gain_slope_lower"]) > 4936, "bridge")
    for i, side in enumerate(("critical", "upper")):
        ext = read("doubled_extension_" + side)
        bounds = ext["amplitude_interval_dyadic_numerators"]
        check(Q(bounds[1-i], ext["dyadic_denominator"]) == Q(bridge["amplitude_bounds"][i])
              and Q(ext["gain_derivative"][0]) > 0, side)
        if i == 0:
            check(bounds[0] == 0, side)
        else:
            a, b = map(Q, ext["gain_interval_inward"])
            check(a < Q("15.3") < b, side)
    trap, fixed, adaptive = map(read, ["figure6_trap_certificate", "figure6_basin_replay",
                                        "figure6_basin_certificate"])
    check(fixed["status"] == adaptive["status"] == "entered_trap"
          and fixed["verified_events"] == adaptive["verified_events"] == 293
          and fixed["precision_bits"] == adaptive["precision_bits"]
          and fixed["verified_time"] == adaptive["verified_time"]
          and fixed["endpoint_scaled"] == adaptive["endpoint_scaled"], "arrival")
    radius = Q(trap["trap_radius_scale"], trap["scale"])
    dist = max(abs(Q(x, 1 << fixed["precision_bits"]) - Q(y, trap["scale"]))
               for pair, y in zip(fixed["endpoint_scaled"], trap["section_center_scaled"],
                                  strict=True) for x in pair)
    check(radius == Q(1, 2**32) and dist < Q("1.35e-10") < radius
          and trap["triple_return_image_radius_scale_upper"] < trap["trap_radius_scale"]
          and Q(trap["triple_return_derivative_norm_upper"]) < 1, "trap")
    for branch, a, b in (("primary", "15", "15.004"), ("doubled", "15.2996", "15.3")):
        stem = f"gain_bands/{branch}-pilot"
        band = read(stem + "-certificate")
        check(digest(BASE/(stem+".json")) == band["input_sha256"] and
              band["status"] == "anchored_partial_range" and band["nominal_anchor_matches"]
              and band["joined_edges"] == 3 and band["certified_cells"] == 4 and
              list(map(Q, band["anchor_connected_range"])) == [Q(a), Q(b)] and
              list(map(Q, band["boundary_range"])) ==
              [Q("-3.17") + Q(sign, 2**27) for sign in (-1,1)], branch)
    print("Saved records consistent: primary 193, doubled 192, transient 293, bands 4+4.")
    print("No interval replay performed.")


if __name__ == "__main__":
    main()
