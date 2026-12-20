"""Draw the four-piece wiring and cycle diagrams. Only ReportLab is required."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor, white
from pathlib import Path

def ports(h, r, c):
    return r + 2 * (r ^ c ^ (1 - h)), (r if c else h) + 2 * (r ^ (h * c))

c = Canvas(
    str(Path(__file__).with_name("wiring.pdf")), pagesize=(490, 158), invariant=1
)
c.setAuthor("Mack Grenfell")
c.setTitle("Four-piece wiring")
ink = HexColor("#101010")
charcoal = HexColor("#242424")
grey = HexColor("#494949")
c.setLineCap(1)


def line(x, y, u, v, col, w=1.5):
    c.setStrokeColor(col)
    c.setLineWidth(w)
    c.line(x, y, u, v)


def node(x, y, r=4):
    c.setFillColor(ink)
    c.circle(x, y, r, fill=1, stroke=0)


def txt(x, y, s, col=ink, size=10, b=False):
    c.setFillColor(col)
    c.setFont("Helvetica-Bold" if b else "Helvetica", size)
    c.drawCentredString(x, y, s)


def label(x, y, s, j, col):
    txt(x - 1.5, y - 3, s, col, 11, True)
    txt(x + 4.8, y - 5, str(j), col, 7, True)


def port(x, y, j, col):
    c.setLineWidth(1.3)
    c.setStrokeColor(col)
    c.setFillColor(col if j >= 2 else white)
    c.circle(x, y, 6.15, fill=1, stroke=1)
    txt(x, y - 2.85, str(j), white if j >= 2 else col, 8.4, True)


for h, X in enumerate([120, 370]):
    line(X, 45, X, 110, ink)
    for r, y in enumerate([110, 45]):
        node(X, y)
        txt(X + 19, y + (8 if not r else -15), "row " + str(r), ink, 8)
        for j, dx in enumerate([-1, 1]):
            x = X + dx * 57
            line(X, y, x, y, ink)
            Y = y + (25 if not r else -25)
            line(x, y, x, Y, charcoal)
            d, b = ports(h, r, j)
            port(x, Y, b, charcoal)
            label(x + dx * 17, Y, "B", j, charcoal)
            c.setDash(3, 2)
            line(x, y, x + dx * 31, y, grey, 1.1)
            c.setDash()
            port(x + dx * 31, y, d, grey)
            label(x + dx * 47, y, "D", h, grey)
            node(x, y)
    txt(X, 145, "HALF  " + str(h), ink, 9.3, True)
c.save()

# Second figure. Align the two active pairs across rows.
c = Canvas(str(Path(__file__).with_name("layers.pdf")),
           pagesize=(490, 107), invariant=1)
c.setTitle("Ordinary and padded layers")
c.setAuthor("Mack Grenfell")
c.setLineCap(1)
for padded, y in [(False, 82), (True, 28)]:
    c.setFillColor(ink)
    c.setFont("Helvetica-Bold", 10)
    c.drawString(2, y-3, "Padded" if padded else "Ordinary")
    line(81, y, 478, y, ink, 1.35)
    for i, x in enumerate([113, 180, 247, 314, 381, 448]):
        if i in [2, 3] and not padded:
            continue
        small = i in [2, 3]
        if small: c.setDash(2.4, 2.5)
        line(x, y, x, y+19, grey if small else ink, 1.25)
        c.setDash()
        c.setStrokeColor(ink)
        c.setFillColor(ink if i % 2 else white)
        c.setLineWidth(1.25)
        c.circle(x, y, 4.2, fill=1, stroke=1)
        c.setFillColor(ink)
        c.setFont("Times-Italic", 13)
        x0 = x-(8 if i > 3 else (3 if small else 5))
        letter = "LRlrLR"[i]
        c.drawString(x0, y-18, letter)
        c.setFont("Times-Italic", 9)
        x1=x0+ (8 if not small else 5)
        c.drawString(x1, y-20, "i")
        if i > 3:
            c.setFont("Times-Roman", 8.5)
            c.drawString(x1+3, y-20, "+1")
c.save()

