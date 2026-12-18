# Small SVG helpers shared by draw.py and draw_proofs.py.
from xml.sax.saxutils import escape as E

FONT = "font-family=\"-apple-system,'Segoe UI',Helvetica,Arial,sans-serif\""
K = {  # fill, stroke, dash, text
    'proven': ('#d3f0dc', '#1f7a3f', '', '#0f3d20'),
    'untrusted': ('#ececef', '#7b7f8a', '', '#2f323a'),
    'trusted': ('#fdeccb', '#b9770e', '', '#573703'),
    'data': ('#e3edfb', '#3b6fb5', '', '#17345c'),
    'bad': ('#fbe3df', '#a33a1f', '', '#5c1a0c'),
    'plain': ('#ffffff', '#5b606b', '', '#22252b'),
}


class S:
    def __init__(s, w, h, title, desc):
        s.w, s.h, s.t, s.d, s.o = w, h, title, desc, []

    def text(s, x, y, t, size=14, color='#22252b', anchor='middle', bold=False, italic=False):
        s.o.append(f'<text x="{x}" y="{y}" font-size="{size}" fill="{color}" text-anchor="{anchor}"'
                   + (' font-weight="600"' if bold else '') + (' font-style="italic"' if italic else '')
                   + f'>{E(t)}</text>')

    def box(s, x, y, w, h, kind, head, lines=(), size=15):
        f, st, da, tc = K[kind]
        s.o.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="8" fill="{f}" stroke="{st}" stroke-width="1.8"'
                   + (f' stroke-dasharray="{da}"' if da else '') + '/>')
        n = len(lines)
        cy = y + h / 2 - (n * 18) / 2 + 5
        s.text(x + w / 2, cy, head, size, tc, bold=True)
        for i, l in enumerate(lines):
            s.text(x + w / 2, cy + 19 * (i + 1), l, 13, tc)

    def circle(s, x, y, r, kind, label='', size=12):
        f, st, _, tc = K[kind]
        s.o.append(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{f}" stroke="{st}" stroke-width="1.6"/>')
        if label:
            s.text(x, y + 4, label, size, tc)

    def line(s, pts, color='#9aa0ab', dash=False, width=1.4):
        d = 'M' + ' L'.join(f'{a} {b}' for a, b in pts)
        s.o.append(f'<path d="{d}" fill="none" stroke="{color}" stroke-width="{width}"'
                   + (' stroke-dasharray="4 4"' if dash else '') + '/>')

    def arrow(s, pts, color='#3a3e47', dash=False, label=None, lx=None, ly=None):
        d = 'M' + ' L'.join(f'{a} {b}' for a, b in pts)
        s.o.append(f'<path d="{d}" fill="none" stroke="{color}" stroke-width="2"'
                   + (' stroke-dasharray="5 4"' if dash else '') + ' marker-end="url(#a)"/>')
        if label:
            s.text(lx, ly, label, 12, '#3a3e47', 'middle', italic=True)

    def legend(s, y, items, x=30):
        for k, t, w in items:
            f, st, da, _ = K[k]
            s.o.append(f'<rect x="{x}" y="{y}" width="22" height="14" rx="3" fill="{f}" stroke="{st}" stroke-width="1.5"/>')
            s.text(x + 30, y + 12, t, 13, '#3a3e47', 'start')
            x += w

    def save(s, name):
        open(f'docs/images/{name}.svg', 'w', encoding='utf-8', newline='\n').write(
            f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {s.w} {s.h}" width="{s.w}" height="{s.h}" '
            f'role="img" aria-labelledby="t d" {FONT}>\n<title id="t">{E(s.t)}</title>\n<desc id="d">{E(s.d)}</desc>\n'
            '<defs><marker id="a" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" '
            'orient="auto-start-reverse"><path d="M0 0L10 5L0 10z" fill="#3a3e47"/></marker></defs>\n'
            f'<rect x="0.5" y="0.5" width="{s.w - 1}" height="{s.h - 1}" rx="12" fill="#ffffff" stroke="#d9dbe0"/>\n'
            + '\n'.join(s.o) + '\n</svg>\n')


