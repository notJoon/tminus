"""Render docs/demo/tminus.gif: SVG frames -> headless Chrome PNGs -> ffmpeg GIF.

Usage: python3 docs/demo/make_gif.py   (CHROME overrides the browser binary)
"""
import os
import subprocess
import tempfile
from html import escape

W, H = 1000, 450
CHROME = os.environ.get("CHROME", "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome")
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "tminus.gif")

BLUE, ORANGE, GRAY, GOLD, GREEN, RED, NAVY = (
    "#4472C4", "#ED7D31", "#A5A5A5", "#FFC000", "#70AD47", "#C00000", "#1F3864")
SANS = "Apple SD Gothic Neo, Helvetica, sans-serif"
MONO = "Menlo, monospace"

STAGES = ["입력", "tminus-lower", "vcgen", "Z3", "결과"]
SUBS = ["Go 코드 + spec", "Go → IR", "기호 실행", "SMT 풀이", "반례 / 통과"]

CODE = [
    "func Foo(x int) int {",
    "    if x < 0 {",
    "        return -x",
    "    }",
    "    return x",
    "}",
]


def box(x, y, w, h, fill, stroke=None, rx=10, shadow=True):
    s = stroke or fill
    f = ' filter="url(#sh)"' if shadow else ""
    return f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{rx}" fill="{fill}" stroke="{s}" stroke-width="2"{f}/>'


def text(x, y, t, size=18, fill="#222", weight="normal", anchor="start", font=SANS):
    return (f'<text x="{x}" y="{y}" font-family="{font}" font-size="{size}" fill="{fill}" '
            f'font-weight="{weight}" text-anchor="{anchor}" xml:space="preserve">{escape(t)}</text>')


def block_arrow(x, y, w, h, fill):
    # PowerPoint "right arrow" shape.
    t, hw = h * 0.28, min(w * 0.45, h * 0.6)
    pts = [(x, y + t), (x + w - hw, y + t), (x + w - hw, y), (x + w, y + h / 2),
           (x + w - hw, y + h), (x + w - hw, y + h - t), (x, y + h - t)]
    return f'<polygon points="{" ".join(f"{a},{b}" for a, b in pts)}" fill="{fill}"/>'


def line_arrow(x1, y1, x2, y2, color=NAVY):
    return f'<line x1="{x1}" y1="{y1}" x2="{x2}" y2="{y2}" stroke="{color}" stroke-width="3" marker-end="url(#ah)"/>'


def pipeline(active, done_color):
    out, bw, gap, x0, y = [], 150, 40, 30, 28
    for i, (name, sub) in enumerate(zip(STAGES, SUBS)):
        x = x0 + i * (bw + gap)
        if i < active:
            fill, fg = "#DAE3F3", NAVY
        elif i == active:
            fill, fg = done_color if i == 4 else BLUE, "white"
        else:
            fill, fg = "#EDEDED", "#888"
        out.append(box(x, y, bw, 68, fill, shadow=i == active))
        out.append(text(x + bw / 2, y + 30, name, 18, fg, "bold", "middle"))
        out.append(text(x + bw / 2, y + 54, sub, 14, fg, anchor="middle"))
        if i < 4:
            out.append(block_arrow(x + bw + 6, y + 20, gap - 12, 28, GRAY if i >= active else BLUE))
    return "".join(out)


def code_card(x, y, hl=None, hl_color=GOLD):
    out = [box(x, y, 380, 230, "white", "#BFBFBF"),
           box(x, y, 380, 34, NAVY, rx=10, shadow=False),
           f'<rect x="{x}" y="{y + 20}" width="380" height="14" fill="{NAVY}"/>',
           text(x + 14, y + 23, "demo.go", 15, "white", "bold")]
    for i, ln in enumerate(CODE):
        ly = y + 66 + i * 27
        if hl is not None and i in hl:
            out.append(f'<rect x="{x + 6}" y="{ly - 19}" width="368" height="26" rx="5" fill="{hl_color}" opacity="0.45"/>')
        out.append(text(x + 16, ly, ln, 16, "#222", font=MONO))
    return "".join(out)


def spec_card(x, y, pre=False):
    h = 230
    out = [box(x, y, 500, h, "white", "#BFBFBF"),
           box(x, y, 500, 34, ORANGE, rx=10, shadow=False),
           f'<rect x="{x}" y="{y + 20}" width="500" height="14" fill="{ORANGE}"/>',
           text(x + 14, y + 23, "demo.spec.json", 15, "white", "bold")]
    rows = [("decls", "x : int  (임의의 값)"),
            ("steps", "r := Foo(x)"),
            ("post", "(>= post_r 0)   ; 결과는 음수가 아니다")]
    if pre:
        rows.insert(1, ("pre", "(distinct pre_x MinInt64)"))
    for i, (k, v) in enumerate(rows):
        ry = y + 70 + i * 38
        color = GREEN if k == "pre" else ORANGE
        out.append(box(x + 14, ry - 20, 64, 28, color, rx=14, shadow=False))
        out.append(text(x + 46, ry, k, 14, "white", "bold", "middle"))
        out.append(text(x + 92, ry, v, 16, "#222", font=MONO))
    return "".join(out)


def caption(t):
    return box(30, 382, 940, 48, "#F2F2F2", "#D9D9D9", shadow=False) + text(500, 413, t, 19, NAVY, "bold", "middle")


def scene(i):
    body, cap, done = "", "", RED
    if i == 0:
        body = code_card(30, 130) + spec_card(470, 130)
        cap = "Go 함수와 spec(사전·사후 조건)을 입력으로 받습니다"
    elif i == 1:
        body = code_card(30, 130)
        body += line_arrow(420, 245, 500, 245)
        body += box(510, 150, 200, 190, "white", BLUE)
        body += text(610, 185, "tminus-lower", 18, BLUE, "bold", "middle")
        body += "".join(text(530, 225 + k * 32, s, 16) for k, s in enumerate(
            ["① go list -export", "② 타입 검사", "③ 필요한 함수만 선택", "④ IR로 낮춤"]))
        body += line_arrow(712, 245, 770, 245)
        body += box(780, 185, 190, 120, "#DAE3F3", BLUE)
        body += text(875, 235, "IR v3", 22, NAVY, "bold", "middle")
        body += text(875, 265, "(JSON)", 16, NAVY, anchor="middle")
        cap = "Go 프론트엔드가 코드를 타입 검사하고 언어 중립 IR로 변환합니다"
    elif i == 2:
        body = code_card(30, 130, hl={1})
        body += box(470, 130, 500, 230, "white", "#BFBFBF")
        body += box(620, 145, 200, 44, BLUE) + text(720, 174, "x  (기호 값)", 17, "white", "bold", "middle")
        body += line_arrow(690, 190, 590, 245) + line_arrow(750, 190, 850, 245)
        body += text(600, 220, "x < 0", 15, NAVY, "bold", "end") + text(800, 220, "x ≥ 0", 15, NAVY, "bold")
        body += box(490, 255, 210, 80, "#FBE5D6", ORANGE) + box(740, 255, 210, 80, "#E2F0D9", GREEN)
        body += text(595, 288, "r = -x", 18, "#222", "bold", "middle", MONO)
        body += text(595, 316, "(64비트 wrap 포함)", 14, "#555", anchor="middle")
        body += text(845, 288, "r = x", 18, "#222", "bold", "middle", MONO)
        body += text(845, 316, "경로 조건 x ≥ 0", 14, "#555", anchor="middle")
        cap = "vcgen이 모든 경로를 기호적으로 실행해 검증 조건을 만듭니다"
    elif i == 3:
        body = box(130, 140, 420, 200, "white", "#BFBFBF")
        body += text(340, 180, "질문: 이런 x가 존재하는가?", 18, NAVY, "bold", "middle")
        body += text(340, 230, "경로 조건 ∧ ¬(r ≥ 0)", 20, "#222", "bold", "middle", MONO)
        body += text(340, 275, "(사후 조건을 깨는 입력)", 16, "#555", anchor="middle")
        body += text(340, 310, "smtenc → SMT-LIB", 15, "#888", anchor="middle", font=MONO)
        body += block_arrow(570, 210, 90, 60, GOLD)
        body += f'<ellipse cx="790" cy="240" rx="110" ry="80" fill="{BLUE}" filter="url(#sh)"/>'
        body += text(790, 235, "Z3", 34, "white", "bold", "middle")
        body += text(790, 268, "→ sat", 22, GOLD, "bold", "middle", MONO)
        cap = "SMT로 인코딩해 Z3에게 \"사후 조건을 깨는 입력이 있는가?\"를 묻습니다"
    elif i == 4:
        body = code_card(30, 130, hl={1, 2}, hl_color="#FF7C80")
        body += box(470, 130, 500, 230, "white", RED)
        body += box(470, 130, 500, 40, RED, shadow=False) + f'<rect x="470" y="155" width="500" height="15" fill="{RED}"/>'
        body += text(490, 157, "✗ FAIL  ·  반례 발견 (sat)", 18, "white", "bold")
        body += text(490, 210, "pre_x  = -9223372036854775808", 17, "#222", "bold", font=MONO)
        body += text(490, 245, "post_r = -9223372036854775808", 17, RED, "bold", font=MONO)
        body += text(490, 295, "MinInt64를 부호 반전하면 overflow로", 16, "#444")
        body += text(490, 322, "다시 MinInt64가 되어 r < 0 입니다", 16, "#444")
        cap = "tminus가 사후 조건을 깨는 구체적 입력(반례)을 돌려줍니다"
    else:
        done = GREEN
        body = spec_card(30, 130, pre=True)
        body += block_arrow(545, 220, 70, 50, GRAY)
        body += box(640, 150, 330, 190, "#E2F0D9", GREEN)
        body += text(805, 220, "✓ PASS", 40, GREEN, "bold", "middle")
        body += text(805, 265, "unsat: 반례 없음", 20, "#222", "bold", "middle", MONO)
        body += text(805, 300, "모든 x에 대해 r ≥ 0 증명", 16, "#444", anchor="middle")
        cap = "사전 조건으로 MinInt64를 제외하면 모든 입력에 대해 증명됩니다"
    return f'''<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">
<defs>
<filter id="sh" x="-10%" y="-10%" width="130%" height="140%"><feDropShadow dx="3" dy="4" stdDeviation="3" flood-opacity="0.22"/></filter>
<marker id="ah" markerUnits="userSpaceOnUse" markerWidth="14" markerHeight="14" viewBox="0 0 10 10" refX="8" refY="5" orient="auto"><path d="M0,0 L10,5 L0,10 z" fill="{NAVY}"/></marker>
</defs>
<rect width="{W}" height="{H}" fill="white"/>
{pipeline(min(i, 4), done)}{body}{caption(cap)}
</svg>'''


HOLDS = [3.0, 3.0, 3.5, 3.5, 4.5, 4.0]


def main():
    with tempfile.TemporaryDirectory() as tmp:
        concat = []
        for i, hold in enumerate(HOLDS):
            svg, png = os.path.join(tmp, f"{i}.svg"), os.path.join(tmp, f"{i}.png")
            with open(svg, "w") as f:
                f.write(scene(i))
            subprocess.run([CHROME, "--headless=new", "--hide-scrollbars", "--force-device-scale-factor=1",
                            f"--window-size={W},{H}", f"--screenshot={png}", f"file://{svg}"],
                           check=True, capture_output=True)
            concat += [f"file '{png}'", f"duration {hold}"]
        concat.append(f"file '{os.path.join(tmp, f'{len(HOLDS) - 1}.png')}'")
        lst = os.path.join(tmp, "list.txt")
        with open(lst, "w") as f:
            f.write("\n".join(concat) + "\n")
        subprocess.run(["ffmpeg", "-y", "-loglevel", "error", "-f", "concat", "-safe", "0", "-i", lst,
                        "-vf", "fps=10,split[a][b];[a]palettegen=stats_mode=diff[p];[b][p]paletteuse=dither=none",
                        "-loop", "0", OUT], check=True)
    print(OUT)


if __name__ == "__main__":
    main()
