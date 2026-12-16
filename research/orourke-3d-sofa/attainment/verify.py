"""Compile and replay the auxiliary lemmas in this directory."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# Dependency order matters for TransferLift and SmallMargin.
TARGETS = {
    "Directions": ("Directions", "small_dense dense_slices kernel"),
    "CommonPressure": ("Pressure", "common_probability"),
    "TwoCubes": ("TwoCubes", "plateau slope tail centered axis gate offset triangle projection loss"),
    "ShortTube": ("ShortTube", "trapezoid triangle slab pitch plateau slope truncate gap volume"),
    "NegativeTilts": ("NegativeTilts", "strip budget seam margin restrict lift negative curved"),
    "ThresholdGate": ("ThresholdGate", "pairing cross first_support second_support support_signs "
                      "compressed density normal restricted length cost outer centering score"),
    "OrderedEdges": ("OrderedEdges", "companion end_section cosine steep unconditional planar pair "
                     "height tangent quadratic"),
    "EdgeMass": ("EdgeMass", "join bounded unbounded zero_terms strict_moment pair_mass"),
    "EdgeClamp": ("EdgeClamp", "forced direction step level unilateral sectionBound translated "
                  "gain area budget excess residual"),
    "TubeEnd": ("TubeEnd", "forward projection square diameter mean mixed backward slab"),
    "SwitchBoundary": ("SwitchBoundary", "both_boundaries"),
    "SwitchBarriers": ("SwitchBarriers", "graph two_tests weighted separated lower response opposite"),
    "ThresholdLevels": ("ThresholdLevels", "record tilt lift height order upper quadrant"),
    "TransferLift": ("SwitchBoundary", "no_transfer_lift"),
    "CapEstimate": ("Cap", "positive_bound no_escape extinction"),
    "SlabBridge": ("SlabBridge", "enclosure"),
    "VertexLatitudes": ("VertexLatitudes", "compare first_minimum full_face bin absorb "
                        "same_latitude vertical_error"),
    "VertexReplacement": ("VertexReplacement", "reflected curvature interpolate arriving "
                          "increment mass"),
    "VertexLimit": ("VertexLimit", "downward envelope steps two_signs absolute secant"),
    "CubeOccupancy": ("CubeOccupancy", "offset radial budgets height tail sloping second_loss halves"),
    "TubeAxes": ("TubeAxes", "density reciprocal orientation opposite reference ratio exclusive"),
    "BoxLoss": ("BoxLoss", "diagonal sectors gate slab enlarge determinant max_identity mean"),
    "FiberTail": ("FiberTail", "diagonalOrder lineLength opposite interval lowerStrip "
                  "upperStrip lowerWidth upperWidth trapezoids densityPolynomial primitive "
                  "cancelPitch tailCharge"),
    "ChordBall": ("ChordBall", "crossing support ball clearance diameter decreasing nested"),
    "ChordProfile": ("ChordProfile", "coordinate penalty profile onLine sectionIdentity gap decreasing"),
    "LongSections": ("LongSections", "spanPolynomial inverseSpan coversThree strip horizontal "
                     "trapezoidHeight trapezoidArea envelope"),
    "PairProjection": ("PairProjection", "compulsory first_negative second_negative cap coordinates "
                       "first_face other_face shifts sectionBound replace_upper replace_lower"),
    "PinchedGate": ("PinchedGate", "common separation upperWitness normalIdentities change slopes "
                    "cap signs first second pointOnSecond share secant"),
    "SlabStripLimit": ("SlabStripLimit", "ordered count coefficient supportSum critical cancelCenters finiteDifference strictGain cancelLinear"),
    "AxisProjection": ("AxisProjection", "tilt heightMin transverse tiltedHeight innerBase radialMargin sqrtMargin exactSign"),
    "TiltGap": ("TiltGap", "segment fixedTilt endBox pairSize compulsory transport "
                "transferLoss signCost rootError"),
    "VertexRigidity": ("VertexRigidity", "no_return deficit two_bases dual erased"),
    "QuadraticLimit": ("QuadraticLimit", "sample_sign tangent monotone no_strip"),
    "GraphLaws": ("GraphLaws", "jacobian mass moment cancel positive cutoff negative "
                  "triangleMoment largeSide equalEnds gapRate cornerChange"),
    "RectangleCut": ("RectangleCut", "horizontal transverse far fiber keep"),
    "NarrowCut": ("NarrowCut", "coordinates centroid top side segment gain fiber noStrip"),
    "AverageEdge": ("AverageEdge", "localize far alongSection lip window cube powerBalance"),
    "SlabGrowth": ("SlabGrowth", "offsets exterior lossPowers triangle projected upperRate "
                   "cutoff fifth"),
    "SlabEnvelope": ("SlabEnvelope", "critical balance normalize log_step iterate uniform_bound "
                     "chain logarithmic_floor witnesses window_range endpoint plane local_slope chord "
                     "oscillation dyadic"),
    "Staircase": ("Staircase", "chain vertical obstruction curveValue crossTerm flat"),
    "AngleGrowth": ("AngleGrowth", "transverse pairings graph secant derivative errorGap "
                    "height running gapCost wrongSign"),
    "ParabolaContacts": ("ParabolaContacts", "sample transverse integrateParts monotoneGap "
                          "quotient propagate exponentFirst exponentSecond exponentGap "
                          "coneSlope orientation chordCoefficient strictChord"),
    "PowerContact": ("PowerContact", "secondSample sampleBound propagation powers scales "
                     "rootError horizontal stepCost"),
    "ValleyFlux": ("ValleyFlux", "support order mean flux level cut band area differential "
                   "integratingFactor"),
    "RadialArea": ("RadialArea", "quadrant slope axes depth resultant weighted divergence "
                   "difference normalized slow fast euler"),
    "FaceProfiles": ("FaceProfiles", "paired triangle bounded_mass rigidity unique_affine vertex"),
    "VertexEnergy": ("VertexEnergy", "graph flux weight rate slopes triangle support"),
    "ConeEndpoint": ("ConeEndpoint", "affine_mass no_mass section_bound sweep confined empty_section "
                     "beyond left_secant affine_mean sector"),
    "EndpointCut": ("EndpointCut", "exterior tilted depth reflected top lost thickness neighbor "
                    "interpolate"),
    "SparseSupports": ("SparseSupports", "vertical horizontal transverse"),
    "CubicContacts": ("CubicContacts", "powers transverse height witness no_cover"),
    "ScaleComparison": ("ScaleComparison", "no_release"),
    "SwitchTorque": ("SwitchTorque", "components upper_needed opposite_needed weight_ratio"),
    "SwitchSection": ("SwitchSection", "trimmed end_rate low larger high_gap opposite "
                      "incompatible common collinear"),
    "HeightCharge": ("HeightCharge", "vanishing_weight excess large_slope cutoff incompatible"),
    "PressureStrips": ("PressureStrips", "height probe triangle thresholds strip inverse scale"),
    "OrderedPressure": ("OrderedPressure", "ordered earlier decrease separate one_side overlap absorb"),
    "OuterFlux": ("OuterFlux", "positions retain probe gain product scales restricted"),
    "HeightWindows": ("HeightWindows", "aligned other witness short_interval rectangle quadratic "
                      "crossing smaller_slope"),
    "GapArea": ("GapArea", "gate_box tilt_at_witness patch incompatible_areas "
                "sample first_patch second_patch"),
    "EndCorrection": ("EndCorrection", "skew first second corner"),
    "FrameRates": ("FrameRates", "normalize transverse fixed_third lower_corner"),
    "EndVariation": ("EndVariation", "rate first second protect fiber end_area tilt"),
    "FlatRow": ("FlatRow", "transverse_weight upper_weight incompatible patch "
                "lower_rate lower_gain second_wall"),
    "FlatCharge": ("FlatCharge", "lower_component lower_sign material_projection support_gap "
                   "support_error positive_margin inner_extreme"),
    "FlatBand": ("FlatBand", "tilt second_slope retained upper_rate signed_projection "
                 "lower_sign integrate final_area"),
    "FlatCuts": ("FlatCuts", "direction opposite height pair tilt monotone ordered complement sides cuts"),
    "FlatExtreme": ("FlatExtreme", "bottom signed_bound projection squeeze absolute_moment cancel"),
    "FlatParallel": ("FlatParallel", "second first lower inner corner scale outer absorb height weights"),
    "FlatModulus": ("FlatModulus", "witness curvature inner derivative first support integrate "
                    "steps fixed"),
    "FlatSigned": ("FlatSigned", "upper residual packet clipped charge radius ratio steps fixed"),
    "FlatEnds": ("FlatEnds", "half top_box probe bottom_box lower signed absorb steps fixed both"),
    "FlatHeights": ("FlatHeights", "probes box axis far rectangle increment coefficient same other "
                    "incompatible"),
    "FlatMatching": ("FlatMatching", "segment strip tangent probe ratio threshold offset width"),
    "FlatHigh": ("FlatHigh", "displaced bands scales upper moment fraction"),
    "ReverseCuts": ("ReverseCuts", "fixed_first signed_slope tilt selected small_change correction "
                    "both_slacks lower_cost"),
    "FlatExclusion": ("FlatExclusion", "crossing short sum_lengths lower_rate slope_change "
                      "bottom_box interval incompatible"),
    "SideDepth": ("SideDepth", "cap nonnegative transverse floor strip loss quartic mixed"),
    "SideDepthNumeric": ("SideDepthNumeric", "sqrt2_bounds frame_orthonormal pentagon_area wall_tangent below_old_bounds side_depth_margin"),
    "BoltExtension": ("BoltExtension", "mesh_diameter height_span shift_cont shifted_y legal lengthen free_witness volume_floor"),
    "RotationBudget": ("RotationBudget", "path_bound arc_count double_screw_below volume_gap level_threshold block_budget"),
    "TunnelPhase": ("TunnelPhase", "accepts_iff switch_iff Chain.trans Chain.of_reflTransGen Chain.at_least_one touches_self one_transfer"),
    "BranchBudget": ("BranchBudget", "transfersFrom_map labelTransfers_map transfersFrom_append transfersFrom_le labelTransfers_append labelTransfers_const labelTransfers_le_blocks Chain.map"),
    "SmallMargin": ("SmallMargin", "fixed_first stop height box projection_cost mean"),
    "EndTransfer": ("EndTransfer", "projections end_cut height_support lost_line initial budget means"),
    "HorizontalEnds": ("HorizontalEnds", "select_top height crossing short last step stopped_sum"),
    "HorizontalPower": ("HorizontalPower", "height cancellation split projection rectangle crossing area exponents step"),
    "HorizontalCut": ("HorizontalCut", "cut supports interior probe facet projection charge empty deficit"),
    "HorizontalExclusion": ("HorizontalExclusion", "corner probe box partial_gap full_bound separate scale incompatible"),
    "CutBounds": ("CutBounds", "coordinates retained level_gap comparison slacks incompatible_volumes"),
    "ObliqueCuts": ("ObliqueCuts", "projection select_side three_points"),
    "StripNumbers": ("StripNumbers", "allocation diagonal horizontal gain_powers "
                     "transverse merge closing_powers"),
}


def inputs():
    sources = {p.stem: p for p in HERE.glob("*.lean")}
    if set(sources) != set(TARGETS):
        raise ValueError(f"Update the audit for {sorted(set(sources) ^ set(TARGETS))}")
    imports = set()
    names = []
    for module, (namespace, local) in TARGETS.items():
        source = sources[module].read_text(encoding="utf8")
        if re.findall(r"^#print axioms (\S+)$", source, re.M) != local.split():
            raise ValueError(f"Audit entries changed in {module}")
        imports.update(re.findall(r"^import (\S+)$", source, re.M))
        names.extend(f"OrourkeSofa.{namespace}.{name}" for name in local.split())
    if len(set(names)) != len(names):
        raise ValueError("Duplicate declaration")
    return sorted(imports - sources.keys()), names


def audit(names, output):
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output)
    accepted = re.findall(r"'([^']+)' does not depend on any axioms", output)
    for name, axioms in reports:
        extra = {item.strip() for item in axioms.split(",")} - AXIOMS
        if extra:
            raise ValueError(f"Unexpected axioms for {name}: {sorted(extra)}")
        accepted.append(name)
    if sorted(accepted) != sorted(names):
        raise ValueError("The requested declarations and the reports differ")
    print(f"Checked {len(names)} axiom reports.", flush=True)


def check(folder, names):
    os.environ["LEAN_PATH"] = os.pathsep.join([str(folder), os.environ["LEAN_PATH"]])
    reports = []
    for module in TARGETS:
        print(f"Compiling {module}", flush=True)
        result = subprocess.run(
            ["lean", "-DwarningAsError=true", "-R", HERE, "-o",
             folder / f"{module}.olean", HERE / f"{module}.lean"],
            cwd=ROOT, stdout=subprocess.PIPE, text=True,
        )
        if result.returncode:
            print(result.stdout, file=sys.stderr)
            result.check_returncode()
        reports.append(result.stdout)
    audit(names, "\n".join(reports))
    combined = "AttainmentLemmas"
    source = folder / f"{combined}.lean"
    source.write_text("".join(f"import {module}\n" for module in TARGETS), encoding="utf8")
    subprocess.run(
        ["lean", "-DwarningAsError=true", "-R", folder, "-o",
         folder / f"{combined}.olean", source], cwd=ROOT, check=True,
    )
    export = folder / "auxiliary.ndjson"
    with export.open("xb") as out:
        subprocess.run(["leanexport", combined, "--", *names], stdout=out, cwd=ROOT, check=True)
    digest = hashlib.sha256()
    with export.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    print(f"Export SHA-256 {digest.hexdigest()}", flush=True)
    for tool, option in [("leanchecker", "--from-export"), ("lean4lean", "--import")]:
        subprocess.run([tool, option, export], check=True, cwd=folder)
        print(f"Accepted by {tool}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-build", action="store_true",
                        help="reuse imported Lake dependencies already built locally")
    parser.add_argument("--in-lake", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    imports, names = inputs()
    if not args.in_lake:
        if not args.skip_build:
            subprocess.run(["lake", "build", *imports], cwd=ROOT, check=True)
        subprocess.run(["lake", "env", sys.executable, Path(__file__).resolve(),
                        "--in-lake"], cwd=ROOT, check=True)
        return
    with tempfile.TemporaryDirectory(prefix="sofa-lemmas-") as path:
        check(Path(path).resolve(), names)


if __name__ == "__main__":
    main()
