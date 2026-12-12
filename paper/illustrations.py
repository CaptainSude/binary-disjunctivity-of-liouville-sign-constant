"""Generate the two vector figures. Prebuilt figures are included."""
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from math import atan2, cos, sin
from pathlib import Path
import reportlab
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont

fontdir = Path(reportlab.__file__).parent / "fonts"
for name, filename in [("FigureSans","Vera.ttf"),("FigureBold","VeraBd.ttf"),
                       ("FigureItalic","VeraIt.ttf")]:
    pdfmetrics.registerFont(TTFont(name, str(fontdir / filename)))
ink, ocean, dim, wash, line = [HexColor('#'+s) for s in ('172B39','006B62','52646E','E4F2EF','B7CBCA')]

def figure(name, w, h):
    c = canvas.Canvas(name+'.pdf', pagesize=(w,h), invariant=1, initialFontName='FigureSans')
    c.setTitle(name.replace('-',' ').capitalize())
    c.setAuthor('')
    return c

def text(c, x, y, s, size=10, color=ink, font='FigureSans'):
    c.setFont(font, size)
    c.setFillColor(color)
    c.drawCentredString(x, y, s)

def parity(n):
    p, bit = 2, 0
    while p*p <= n:
        while n % p == 0:
            bit = 1-bit
            n //= p
        p += 1
    return bit ^ (n>1)

def digits():
    c=figure('first-digits',448,54)
    def x(n): return 29+(n-1)*17.72
    word='1100'
    s=''.join(str(parity(n)) for n in range(1,25))
    starts=[n for n in range(1,22) if s[n-1:n+3]==word]
    assert starts==[7,12,19]
    c.setLineWidth(0.55)
    c.setStrokeColor(line)
    c.line(18,31,446,31)
    c.line(18,6,446,6)
    for n in starts:
        c.setFillColor(wash)
        c.rect(x(n)-8.85,6,70.88,25,stroke=0,fill=1)
        c.setStrokeColor(ocean)
        c.setLineWidth(1.35)
        c.line(x(n)-8.85,6,x(n+3)+8.85,6)
    for i,d in enumerate(s,1):
        hit=any(v<=i<v+4 for v in starts)
        text(c,x(i),37,str(i),8.6,dim)
        text(c,x(i),14,d,13,ocean if hit else ink,'FigureBold' if hit else 'FigureSans')
    text(c,6,36,'n',11,dim,'FigureItalic')
    text(c,5,14,'b',13,ink,'FigureItalic')
    text(c,10,11,'n',8,ink,'FigureItalic')
    c.save()

def arrow(c,x1,y1,x2,y2,color):
    t=atan2(y2-y1,x2-x1)
    c.setStrokeColor(color)
    c.setFillColor(color)
    c.setLineWidth(1.1)
    c.line(x1,y1,x2,y2)
    path=c.beginPath()
    path.moveTo(x2,y2)
    for dt in (.43,-.43):
        path.lineTo(x2-5.2*cos(t+dt), y2-5.2*sin(t+dt))
    path.close()
    c.drawPath(path,stroke=0,fill=1)

def square():
    c=figure('parallel-edges',426,89)
    for y in (69,13):
        arrow(c,81,y,195,y,ink)
        text(c,138,y+5,'p, q',12,ink,'FigureItalic')
    for x in (68,208):
        arrow(c,x,57,x,26,ocean)
        text(c,x+(21 if x==208 else -21),38,'r, s',12,ocean,'FigureItalic')
    for x,y,s in [(68,69,'x'),(208,69,'y'),(68,13,"x'"),(208,13,"y'")]:
        text(c,x,y-4,s,15,ink,'FigureItalic')
    c.setStrokeColor(line)
    c.setLineWidth(.6)
    c.line(261,4,261,79)
    for y,s in [(66,'edge to be lifted'),(38,'two witnesses'),(10,'parallel copy')]:
        c.setFillColor(ocean if y==38 else dim)
        c.setFont('FigureSans',11.3)
        c.drawString(278,y,s)
    c.save()

if __name__=='__main__':
    digits()
    square()
