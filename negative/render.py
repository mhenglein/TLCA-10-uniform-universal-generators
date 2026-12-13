"""Pass a DejaVu 2.37 font directory and optionally --extensions or --classification."""
import re
import sys
from html import escape
from pathlib import Path
from urllib.parse import urljoin

from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph

BASE = "https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/614e9ee04da0c1103e9f483a49389c2def6e6d31/negative/"
EXTENSIONS = sys.argv[2:] == ["--extensions"]
CLASSIFICATION = sys.argv[2:] == ["--classification"]
if CLASSIFICATION:
    BASE = "https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/4166a90e942b43065b4cbcd2086602be95d31676/classification/"
elif EXTENSIONS:
    BASE = "https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/b20368fc11dee9d08b47adc5a6117ca9997e5fd0/extensions/"
W, H = A4
M = 52
WIDTH = W - 2*M
INK, TEAL, GREY = "#152737", "#00685F", "#455C6D"
for font in ["Serif", "Serif-Bold", "Sans", "Sans-Bold"]:
    path = Path(sys.argv[1]) / ("DejaVu" + font + ".ttf")
    pdfmetrics.registerFont(TTFont(font, str(path)))
pdfmetrics.registerFontFamily("Serif", normal="Serif", bold="Serif-Bold")


def markup(text):
    def link(match):
        target = urljoin(BASE, match[2])
        return f'<link href="{target}" color="{TEAL}">{match[1]}</link>'
    text = re.sub(r"\[(.+?)\]\((.+?)\)", link, escape(text))
    return re.sub(r"\*\*(.+?)\*\*", r"<b>\1</b>", text)


def paragraph(text, font, size, leading, color=INK, center=False):
    style = ParagraphStyle("text", fontName=font, fontSize=size, leading=leading,
                           textColor=HexColor(color), alignment=int(center))
    p = Paragraph(markup(text), style)
    p.wrap(WIDTH, H)
    return p


def typeset(blocks, size):
    for block in blocks:
        if block.startswith("# "):
            yield paragraph(block[2:], "Sans-Bold", 22, 25), 13
        elif block.startswith("## "):
            yield paragraph(block[3:], "Sans-Bold", 16, 21, TEAL), 10
        elif block.startswith("    "):
            yield paragraph(block.strip(), "Sans", size+0.6, size*1.38, TEAL, True), 10
        else:
            yield paragraph(block, "Serif", size, size*1.32), 8


def draw_page(number, blocks):
    canvas.setFillColor(HexColor(TEAL))
    canvas.setFont("Sans-Bold", 9)
    canvas.drawString(M, H-38, "TLCA 10    /    WEAK COMBINATORY LOGIC")
    canvas.setFont("Sans", 9)
    canvas.drawRightString(W-M, H-38, "13 December 2026")
    canvas.setStrokeColor(HexColor("#B7CCC9"))
    for y in (H-49, 56):
        canvas.line(M, y, W-M, y)
    y = H-64
    for p, gap in typeset(blocks[:-1], SIZE):
        y -= p.height
        p.drawOn(canvas, M, y)
        y -= gap
    print(f"Page {number} spare space {y-56:.1f} pt")
    if y < 56:
        raise ValueError("Text exceeds page")
    note = paragraph(blocks[-1], "Sans", 9, 12)
    note.drawOn(canvas, M, 29)
    canvas.setFillColor(HexColor(GREY))
    canvas.setFont("Sans-Bold", 9)
    canvas.drawRightString(W-M, 31, f"{number}   /   {len(pages)}")
    canvas.showPage()


source = Path("README.md").read_text(encoding="utf-8").strip()
pages = [part.split("\n\n") for part in source.split("\n\n---\n\n")]
if len(pages) != (6 if CLASSIFICATION else 5 if EXTENSIONS else 4):
    raise ValueError("Unexpected page count")
SIZE = 11.25
output = "classification.pdf" if CLASSIFICATION else "factors.pdf" if EXTENSIONS else "ranks.pdf"
canvas = Canvas(output, pagesize=A4, invariant=True)
canvas.setTitle(pages[0][0][2:])
canvas.setAuthor("TLCA 10 research notes")
for index, blocks in enumerate(pages, 1):
    draw_page(index, blocks)
canvas.save()
