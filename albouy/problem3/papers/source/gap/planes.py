"""Draw two orthographic plane sketches as a deterministic vector PDF."""
from pathlib import Path
from math import cos,sin,pi
ops=['1 J 1 j']
ink='0.07 0.22 0.30'
teal='0.00 0.39 0.38'
def path(pts,stroke,fill=None,width=0.9,closed=True,dash=False):
    ops.append(f"q {stroke} RG {width} w")
    if dash: ops.append('[2.3 2] 0 d')
    if fill: ops.append(fill+' rg')
    for i,(x,y) in enumerate(pts):
        ops.append(f'{x:.3f} {y:.3f} '+('l' if i else 'm'))
    if closed: ops.append('h')
    ops.append(('B' if fill else 'S')+' Q')
def dot(x,y,color,r=2.45):
    path([(x+r*cos(a*pi/16),y+r*sin(a*pi/16)) for a in range(32)],color,color,.22)
def triangle(pts,color):
    path(pts,color,None,1.3)
    for p in pts: dot(*p,color)
# Left plane in a basis with the projected angular vector vertical.
path([(25,25),(158,25),(199,72),(66,72)],teal,'0.89 0.96 0.95',.86)
path([(112,4),(112,50)],ink,None,1,False,True)
path([(112,50),(112,109)],ink,None,1.4,False)
path([(112,111),(108.9,103.7),(115.1,103.7)],ink,ink,.8)
path([(112,59),(121,59),(121,50),(112,50)],ink,None,.82,False)
triangle([(65,41),(150,41),(121,68)],teal)
dot(112,50,ink,1.6)
# Vertical planes perpendicular to two different horizontal normals.
def pane(dx,dy,color,fill):
    x,y=337,56
    path([(x,y-30),(x+dx,y+dy-30),(x+dx,y+dy+30),(x,y+30)],color,fill,.86)
ochre='0.49 0.29 0.09'
for xshift,yshift,col,fill in [(73,15,teal,'0.88 0.95 0.95'),(-73,15,ochre,'0.99 0.94 0.87'),
 (-73,-15,teal,'0.81 0.92 0.92'),(73,-15,ochre,'0.98 0.90 0.79')]:
    pane(xshift,yshift,col,fill)
path([(337,7),(337,106)],ink,None,1.55,False)
# Each projected triangle has its centroid at the same centered origin.
triangle([(277,28),(333,78),(401,62)],teal)
triangle([(345,32),(392,58),(274,78)],ochre)
stream=('\n'.join(ops)+'\n').encode('ascii')
objects=[b'<< /Type /Catalog /Pages 2 0 R >>',
 b'<< /Type /Pages /Kids [3 0 R] /Count 1 >>',
 b'<< /Type /Page /Parent 2 0 R /MediaBox [0 0 450 114] /Resources <<>> /Contents 4 0 R >>',
 b'<< /Length %d >>\nstream\n'%len(stream)+stream+b'endstream']
out=b'%PDF-1.4\n'
offsets=[]
for i,obj in enumerate(objects):
    offsets.append(len(out))
    out+=b'%d 0 obj\n'%(i+1)+obj+b'\nendobj\n'
xref=len(out)
out+=b'xref\n0 5\n0000000000 65535 f \n'+b''.join(b'%010d 00000 n \n'%i for i in offsets)
out+=b'trailer\n<< /Root 1 0 R /Size 5 >>\nstartxref\n%d\n%%%%EOF\n'%xref
Path(__file__).with_name('planes.pdf').write_bytes(out)
