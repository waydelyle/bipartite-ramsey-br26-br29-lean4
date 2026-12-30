#!/usr/bin/env python3
"""
Generate publication-grade 2-panel square SVG + PNG diagnostic figure for
Bipartite Ramsey Numbers BR(2, t) (t = 5..9) and the BR(2, 9) <= 37 terminal gap.
"""

from pathlib import Path
import subprocess
import shutil


def build_svg() -> str:
    W, H = 1080, 1080
    lines: list[str] = []
    lines.append(
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">'
    )
    lines.append(
        """<style>
  .bg { fill: #ffffff; }
  .panel { fill: #fafbfc; stroke: #d0d7de; stroke-width: 1.5; rx: 8; }
  .title { font-family: -apple-system, Helvetica, Arial, sans-serif; font-size: 21px; font-weight: 700; fill: #0f172a; }
  .subtitle { font-family: -apple-system, Helvetica, Arial, sans-serif; font-size: 13.5px; fill: #475569; }
  .ptitle { font-family: -apple-system, Helvetica, Arial, sans-serif; font-size: 16px; font-weight: 700; fill: #0f172a; }
  .axis { stroke: #334155; stroke-width: 1.5; }
  .grid { stroke: #e2e8f0; stroke-width: 1; stroke-dasharray: 3,3; }
  .tick { font-family: -apple-system, Helvetica, Arial, sans-serif; font-size: 12.5px; fill: #334155; }
  .label { font-family: -apple-system, Helvetica, Arial, sans-serif; font-size: 13.5px; font-weight: 600; fill: #1e293b; }
  .annot { font-family: -apple-system, Helvetica, Arial, sans-serif; font-size: 12px; fill: #1e293b; }
  .annot-bold { font-family: -apple-system, Helvetica, Arial, sans-serif; font-size: 12.5px; font-weight: 700; fill: #0f172a; }
  .legend { font-family: -apple-system, Helvetica, Arial, sans-serif; font-size: 12px; fill: #1e293b; }
</style>"""
    )
    lines.append(f'<rect class="bg" width="{W}" height="{H}"/>')

    # Main header
    lines.append(
        '<text x="36" y="40" class="title">Bipartite Ramsey bounds and the final inequality at order 37</text>'
    )
    lines.append(
        '<text x="36" y="62" class="subtitle">Pass 2 proves the bound 21 in Lean. The bound 20 requires an external exclusion of the 18 by 13 rectangle.</text>'
    )

    # Panel A: Top (x=36..1044, y=80..548)
    px1, py1, pw1, ph1 = 36, 80, 1008, 468
    lines.append(f'<rect class="panel" x="{px1}" y="{py1}" width="{pw1}" height="{ph1}"/>')
    lines.append(f'<text x="{px1+22}" y="{py1+30}" class="ptitle">A. Bounds for BR(2, t) by source</text>')

    ax1_l, ax1_r, ax1_t, ax1_b = px1 + 102, px1 + pw1 - 36, py1 + 52, py1 + ph1 - 86
    x_min, x_max = 15, 55

    def map_x1(v: float) -> float:
        return ax1_l + (v - x_min) / (x_max - x_min) * (ax1_r - ax1_l)

    for xv in range(15, 56, 5):
        xx = map_x1(xv)
        lines.append(f'<line class="grid" x1="{xx:.1f}" y1="{ax1_t}" x2="{xx:.1f}" y2="{ax1_b}"/>')
        lines.append(f'<text x="{xx:.1f}" y="{ax1_b+20}" text-anchor="middle" class="tick">{xv}</text>')
    lines.append(f'<line class="axis" x1="{ax1_l}" y1="{ax1_b}" x2="{ax1_r}" y2="{ax1_b}"/>')
    lines.append(f'<line class="axis" x1="{ax1_l}" y1="{ax1_t}" x2="{ax1_l}" y2="{ax1_b}"/>')
    lines.append(f'<text x="{(ax1_l+ax1_r)/2:.1f}" y="{ax1_b+44}" text-anchor="middle" class="label">Order N of each part of the host graph</text>')

    # Label, reference interval, parent releases, Pass 2 Lean, combined, note.
    rows_a = [
        ("BR(2, 5)", (17, 17), None, None, None, "17  ·  Collins et al. (2016)"),
        ("BR(2, 6)", (18, 24), (19, 22), (19, 21), (19, 20), "[18, 24] including Kumar (2024)     [19, 21] in Lean     [19, 20] with exhaustive C++"),
        ("BR(2, 7)", (25, 35), (25, 25), None, None, "[25, 35]     25 proved in Lean by P2 (Alert #66)"),
        ("BR(2, 8)", (32, 44), (32, 32), None, None, "[32, 44]     32 in Lean by P2 (Alert #66)"),
        ("BR(2, 9)", (33, 54), (34, 37), (34, 37), None, "[33, 54]     Pass 2 formalizes [34, 37] from P1 and P2"),
    ]

    row_step = (ax1_b - ax1_t) / (len(rows_a) + 0.4)
    for idx, (name, lit, prev, lean_b, comp_b, note) in enumerate(rows_a):
        yc = ax1_t + (idx + 0.7) * row_step
        lines.append(f'<text x="{ax1_l-14}" y="{yc+4:.1f}" text-anchor="end" class="label">{name}</text>')

        xl0, xl1 = map_x1(lit[0]), map_x1(lit[1])
        if lit[0] == lit[1]:
            lines.append(f'<circle cx="{xl0:.1f}" cy="{yc:.1f}" r="6" fill="#64748b"/>')
        else:
            lines.append(f'<line x1="{xl0:.1f}" y1="{yc-13:.1f}" x2="{xl1:.1f}" y2="{yc-13:.1f}" stroke="#94a3b8" stroke-width="6" stroke-linecap="round"/>')
            lines.append(f'<circle cx="{xl0:.1f}" cy="{yc-13:.1f}" r="4" fill="#64748b"/>')
            lines.append(f'<circle cx="{xl1:.1f}" cy="{yc-13:.1f}" r="4" fill="#64748b"/>')

        if prev is not None:
            xp0, xp1 = map_x1(prev[0]), map_x1(prev[1])
            if prev[0] == prev[1]:
                lines.append(f'<circle cx="{xp0:.1f}" cy="{yc-1:.1f}" r="5" fill="#f59e0b"/>')
            else:
                lines.append(f'<line x1="{xp0:.1f}" y1="{yc-1:.1f}" x2="{xp1:.1f}" y2="{yc-1:.1f}" stroke="#f59e0b" stroke-width="5" stroke-linecap="round"/>')

        if lean_b is not None:
            xn0, xn1 = map_x1(lean_b[0]), map_x1(lean_b[1])
            if lean_b[0] == lean_b[1]:
                lines.append(f'<circle cx="{xn0:.1f}" cy="{yc+11:.1f}" r="6.5" fill="#1d4ed8" stroke="#ffffff" stroke-width="1.5"/>')
            else:
                lines.append(f'<line x1="{xn0:.1f}" y1="{yc+11:.1f}" x2="{xn1:.1f}" y2="{yc+11:.1f}" stroke="#1d4ed8" stroke-width="7" stroke-linecap="round"/>')
                lines.append(f'<circle cx="{xn0:.1f}" cy="{yc+11:.1f}" r="4.5" fill="#1e3a8a"/>')
                lines.append(f'<circle cx="{xn1:.1f}" cy="{yc+11:.1f}" r="4.5" fill="#1e3a8a"/>')

        if comp_b is not None:
            xc0, xc1 = map_x1(comp_b[0]), map_x1(comp_b[1])
            lines.append(f'<line x1="{xc0:.1f}" y1="{yc+23:.1f}" x2="{xc1:.1f}" y2="{yc+23:.1f}" stroke="#059669" stroke-width="6" stroke-linecap="round"/>')
            lines.append(f'<circle cx="{xc0:.1f}" cy="{yc+23:.1f}" r="4" fill="#065f46"/>')
            lines.append(f'<circle cx="{xc1:.1f}" cy="{yc+23:.1f}" r="4" fill="#065f46"/>')

        # Place annotation cleanly without clipping
        if idx == 0:
            lines.append(f'<text x="{xl0+16:.1f}" y="{yc+4:.1f}" class="annot-bold">{note}</text>')
        elif idx == 1:
            lines.append(f'<text x="{xl1+18:.1f}" y="{yc+14:.1f}" class="annot-bold">{note}</text>')
        elif idx == 2:
            lines.append(f'<text x="{xl1+18:.1f}" y="{yc+8:.1f}" class="annot-bold">{note}</text>')
        elif idx == 3:
            lines.append(f'<text x="{xl1+18:.1f}" y="{yc+8:.1f}" class="annot-bold">{note}</text>')
        else:
            lines.append(f'<text x="{map_x1(38):.1f}" y="{yc+15:.1f}" class="annot-bold">{note}</text>')

    ly1 = py1 + ph1 - 18
    lines.append(f'<line x1="{px1+44}" y1="{ly1-4}" x2="{px1+72}" y2="{ly1-4}" stroke="#94a3b8" stroke-width="6" stroke-linecap="round"/>')
    lines.append(f'<text x="{px1+80}" y="{ly1}" class="legend">Literature baseline</text>')
    lines.append(f'<line x1="{px1+244}" y1="{ly1-4}" x2="{px1+272}" y2="{ly1-4}" stroke="#f59e0b" stroke-width="5" stroke-linecap="round"/>')
    lines.append(f'<text x="{px1+280}" y="{ly1}" class="legend">P1 and P2</text>')
    lines.append(f'<line x1="{px1+464}" y1="{ly1-4}" x2="{px1+492}" y2="{ly1-4}" stroke="#1d4ed8" stroke-width="7" stroke-linecap="round"/>')
    lines.append(f'<text x="{px1+500}" y="{ly1}" class="legend">Pass 2 Lean, unconditional</text>')
    lines.append(f'<line x1="{px1+706}" y1="{ly1-4}" x2="{px1+734}" y2="{ly1-4}" stroke="#059669" stroke-width="6" stroke-linecap="round"/>')
    lines.append(f'<text x="{px1+742}" y="{ly1}" class="legend">Lean endgame + exhaustive C++</text>')

    # Panel B: Bottom (x=36..1044, y=566..1046)
    px2, py2, pw2, ph2 = 36, 566, 1008, 480
    lines.append(f'<rect class="panel" x="{px2}" y="{py2}" width="{pw2}" height="{ph2}"/>')
    lines.append(f'<text x="{px2+22}" y="{py2+30}" class="ptitle">B. BR(2, 9) &lt;= 37 from the column square sum and the row loss bound</text>')
    lines.append(f'<text x="{px2+22}" y="{py2+50}" class="subtitle">Gap D(k) = k^2 - 43k + 444 &gt;= 2 for 0 &lt;= k &lt;= 17. The edge bound of 239 excludes k = 18.</text>')

    ax2_l, ax2_r, ax2_t, ax2_b = px2 + 102, px2 + pw2 - 36, py2 + 68, py2 + ph2 - 86
    k_min, k_max = 0, 19
    y_min, y_max = 850, 1630

    def map_x2(k: float) -> float:
        return ax2_l + (k - k_min) / (k_max - k_min) * (ax2_r - ax2_l)

    def map_y2(v: float) -> float:
        return ax2_b - (v - y_min) / (y_max - y_min) * (ax2_b - ax2_t)

    # Shaded forbidden region k > 17
    x_cap = map_x2(17.5)
    lines.append(
        f'<rect x="{x_cap:.1f}" y="{ax2_t}" width="{ax2_r - x_cap:.1f}" height="{ax2_b - ax2_t}" fill="#fee2e2" opacity="0.7"/>'
    )
    lines.append(
        f'<line x1="{x_cap:.1f}" y1="{ax2_t}" x2="{x_cap:.1f}" y2="{ax2_b}" stroke="#dc2626" stroke-width="2" stroke-dasharray="5,4"/>'
    )
    lines.append(
        f'<text x="{x_cap - 10:.1f}" y="{ax2_t + 20}" text-anchor="end" class="annot-bold" fill="#b91c1c">Edge bound of 239 (k &lt;= 17)</text>'
    )

    for yv in range(900, 1650, 150):
        yy = map_y2(yv)
        lines.append(f'<line class="grid" x1="{ax2_l}" y1="{yy:.1f}" x2="{ax2_r}" y2="{yy:.1f}"/>')
        lines.append(f'<text x="{ax2_l-12}" y="{yy+4:.1f}" text-anchor="end" class="tick">{yv}</text>')
    for kv in range(0, 20, 2):
        xx = map_x2(kv)
        lines.append(f'<line class="grid" x1="{xx:.1f}" y1="{ax2_t}" x2="{xx:.1f}" y2="{ax2_b}"/>')
        lines.append(f'<text x="{xx:.1f}" y="{ax2_b+20}" text-anchor="middle" class="tick">{kv}</text>')
    lines.append(f'<line class="axis" x1="{ax2_l}" y1="{ax2_b}" x2="{ax2_r}" y2="{ax2_b}"/>')
    lines.append(f'<line class="axis" x1="{ax2_l}" y1="{ax2_t}" x2="{ax2_l}" y2="{ax2_b}"/>')
    lines.append(f'<text x="{(ax2_l+ax2_r)/2:.1f}" y="{ax2_b+44}" text-anchor="middle" class="label">Number k of degree-7 vertices per side (total red edges e = 222 + k)</text>')
    lines.append(
        f'<text x="{px2+28}" y="{(ax2_t+ax2_b)/2:.1f}" text-anchor="middle" class="label" transform="rotate(-90 {px2+28} {(ax2_t+ax2_b)/2:.1f})">Incidence loss / column square sum</text>'
    )

    ks = list(range(19))
    lowers = [36 * (37 - k) + 49 * k for k in ks]
    uppers = [(37 - k) * (24 + k) + 43 * k for k in ks]

    poly_pts = [f"{map_x2(k):.1f},{map_y2(lowers[k]):.1f}" for k in range(18)]
    poly_pts += [f"{map_x2(k):.1f},{map_y2(uppers[k]):.1f}" for k in reversed(range(18))]
    lines.append(f'<polygon points="{" ".join(poly_pts)}" fill="#dbeafe" opacity="0.72"/>')

    pts_lo = " ".join(f"{map_x2(k):.1f},{map_y2(lowers[k]):.1f}" for k in ks)
    pts_up = " ".join(f"{map_x2(k):.1f},{map_y2(uppers[k]):.1f}" for k in ks)
    lines.append(f'<polyline fill="none" stroke="#1d4ed8" stroke-width="3" points="{pts_lo}"/>')
    lines.append(f'<polyline fill="none" stroke="#ea580c" stroke-width="3" points="{pts_up}"/>')

    for k in ks:
        xx = map_x2(k)
        ylo = map_y2(lowers[k])
        yup = map_y2(uppers[k])
        fill_lo = "#1d4ed8" if k <= 17 else "#dc2626"
        fill_up = "#ea580c" if k <= 17 else "#dc2626"
        lines.append(f'<circle cx="{xx:.1f}" cy="{ylo:.1f}" r="4.2" fill="{fill_lo}"/>')
        lines.append(f'<circle cx="{xx:.1f}" cy="{yup:.1f}" r="4.2" fill="{fill_up}"/>')

    # Annotations (cleanly separated from curves and boundary line)
    lines.append(f'<text x="{map_x2(0.4):.1f}" y="{map_y2(1210):.1f}" class="annot-bold" fill="#1e3a8a">k = 0, gap = +444 (1332 vs 888)</text>')

    x17, y17 = map_x2(17), map_y2(lowers[17])
    lines.append(f'<circle cx="{x17:.1f}" cy="{y17:.1f}" r="9" fill="none" stroke="#059669" stroke-width="2.4"/>')
    lines.append(f'<line x1="{x17-6:.1f}" y1="{y17+9:.1f}" x2="{x17-125:.1f}" y2="{y17+128:.1f}" stroke="#059669" stroke-width="1.6"/>')
    lines.append(f'<text x="{x17-132:.1f}" y="{y17+134:.1f}" text-anchor="end" class="annot-bold" fill="#065f46">k = 17 (e = 239), gap = +2 (1553 vs 1551)</text>')
    lines.append(f'<text x="{x17-132:.1f}" y="{y17+152:.1f}" text-anchor="end" class="annot" fill="#065f46">Tightest feasible case across all k &lt;= 17</text>')

    x18, y18 = map_x2(18), map_y2(uppers[18])
    lines.append(f'<line x1="{x18-3:.1f}" y1="{y18+7:.1f}" x2="{x17-18:.1f}" y2="{y18+168:.1f}" stroke="#b91c1c" stroke-width="1.4"/>')
    lines.append(f'<text x="{x17-22:.1f}" y="{y18+184:.1f}" text-anchor="end" class="annot-bold" fill="#b91c1c">k = 18, gap = -6</text>')
    lines.append(f'<text x="{x17-22:.1f}" y="{y18+201:.1f}" text-anchor="end" class="annot" fill="#b91c1c">(excluded by cap)</text>')

    ly2 = py2 + ph2 - 18
    lines.append(f'<line x1="{px2+80}" y1="{ly2-4}" x2="{px2+110}" y2="{ly2-4}" stroke="#1d4ed8" stroke-width="3"/>')
    lines.append(f'<text x="{px2+118}" y="{ly2}" class="legend">Exact column square sum  36(37 - k) + 49k</text>')
    lines.append(f'<line x1="{px2+460}" y1="{ly2-4}" x2="{px2+490}" y2="{ly2-4}" stroke="#ea580c" stroke-width="3"/>')
    lines.append(f'<text x="{px2+498}" y="{ly2}" class="legend">Upper bound on total row loss  (37 - k)(24 + k) + 43k</text>')

    lines.append("</svg>")
    return "\n".join(lines)


def main() -> None:
    out_dir = Path(__file__).resolve().parent
    svg_path = out_dir / "pass2_bipartite_ramsey_summary.svg"
    png_path = svg_path.with_suffix(".png")
    svg_path.write_text(build_svg(), encoding="utf-8")
    if shutil.which("qlmanage"):
        subprocess.run(["qlmanage", "-t", "-s", "2000", "-o", str(out_dir),
                        str(svg_path)], check=True, capture_output=True)
        svg_path.with_suffix(".svg.png").replace(png_path)
    else:
        subprocess.run(["rsvg-convert", "-w", "2000", "-h", "2000", "-o",
                        str(png_path), str(svg_path)], check=True)
    print(f"Wrote {svg_path.name} and {png_path.name}")


if __name__ == "__main__":
    main()
