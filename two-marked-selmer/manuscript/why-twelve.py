"""Render the illustrated introduction. See the source README for fonts."""
import math, os, sys, re
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib import colors
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import Paragraph
from reportlab.lib.enums import TA_LEFT, TA_CENTER
fonts=Path(os.environ.get('PROOF_FONTS','/usr/share/fonts/truetype'))
for alias,name in [('Serif','noto/NotoSerif-Regular'),('SerifB','noto/NotoSerif-Bold'),('SerifI','noto/NotoSerif-Italic'),('SerifBI','noto/NotoSerif-BoldItalic'),('Sans','noto/NotoSans-Regular'),('SansB','noto/NotoSans-Bold'),('SansI','noto/NotoSans-Italic'),('SansBI','noto/NotoSans-BoldItalic'),('Eq','liberation/LiberationSerif-Regular'),('EqI','liberation/LiberationSerif-Italic'),('EqB','liberation/LiberationSerif-Bold'),('EqBI','liberation/LiberationSerif-BoldItalic'),('Math','dejavu/DejaVuSans')]:
    fm.registerFont(TTFont(alias,str(fonts/(name+'.ttf'))))
for x in ['Serif','Sans','Eq']: fm.registerFontFamily(x,normal=x,bold=x+'B',italic=x+'I',boldItalic=x+'BI')
W=612; H=792; left=55; right=W-left; usable=right-left
V=colors.HexColor
paper='#ffffff'; dark='#162e40'; navy='#18384e'; teal='#036660'; mid='#415765'; gold='#9c5519'; light='#bfd1d2'; wash='#eef6f4'; faint='#ecf0f2'; gray='#64747e'
f=Path(sys.argv[1]) if len(sys.argv)>1 else Path('why-twelve.pdf')
f.parent.mkdir(parents=True,exist_ok=True)
cv=Canvas(str(f),pagesize=(W,H),pageCompression=1,invariant=1)
cv.setTitle('Why twelve? A short guide to the two-marked 2-Selmer mean')
cv.setAuthor('Justin Sublette with ChatGPT Astra 6.3 (Apeiros framework)')
cv.setSubject('An illustrated introduction to two proofs of the two-marked 2-Selmer mean. Preprint, Version 1.')
cv.setCreator('Apeiros • Vector Mosaic')
def ink(c): cv.setFillColor(V(c))
def line(x1,y1,x2,y2,c=light,w=.55):
    cv.setStrokeColor(V(c)); cv.setLineWidth(w); cv.line(x1,H-y1,x2,H-y2)
def draw(x,y,t,font='Sans',s=10,c=mid,anchor='left',ls=0):
    assert set(ord(a) for a in t if ord(a) not in fm.getFont(font).face.charWidths)==set(),(t,font)
    width=fm.stringWidth(t,font,s)+ls*(len(t)-1)
    x0=x if anchor=='left' else x-width/2 if anchor=='center' else x-width
    assert x0+width<=right+1 and x0>=left-1, (t,x0,width)
    ink(c); z=cv.beginText(x0,H-y); z.setFont(font,s); z.setCharSpace(ls); z.textOut(t); z.setCharSpace(0); cv.drawText(z)
def rect(x,y,w,h,c): ink(c); cv.rect(x,H-y-h,w,h,stroke=0,fill=1)
def text(y,txt,x=left,w=usable,s=11.6,lead=17.1,font='Serif',c=dark,center=False,log=False):
    plain=re.sub('<[^>]*>', '', txt.replace('&lt;', '<').replace('&gt;', '>').replace('&amp;', '&'))
    for ch in sorted(set(plain)):
        if ord(ch) not in fm.getFont(font).face.charWidths and ch not in '→∣≥≤≈∞∥⟨⟩∆∈★∑−∏⊆√': print('missing',font,ch)
    if font!='Eq': txt=re.sub(r'([→∣≥≤≈∞∥⟨⟩∆∈★∑−∏⊆])',r'<font name="Math">\1</font>',txt)
    p=Paragraph(txt,ParagraphStyle('t',fontName=font,fontSize=s,leading=lead,textColor=V(c),alignment=TA_CENTER if center else TA_LEFT,splitLongWords=0,allowWidows=1,allowOrphans=1))
    _,h=p.wrap(w,1000);p.drawOn(cv,x,H-y-h)
    if log:print(round(y,1),round(y+h,1),txt[:40])
    return y+h
def heading(y,t): draw(left,y+14,t,'SerifB',14.3,teal);return y+23
def start(n,title,section):
    cv.bookmarkPage('s'+str(n));cv.addOutlineEntry(title,'s'+str(n),0)
    draw(left,40,'VECTOR MOSAIC','SansB',8.5,teal,ls=1.15)
    draw(left+103,40,'/','Sans',9,gray)
    draw(left+114,40,'The two-marked 2-Selmer mean','Sans',9,mid)
    draw(right,40,'PREPRINT · VERSION 1','SansB',8.2,mid,'right',.78)
    line(left,52,right,52,light,.75)
    draw(left,90,title,'SerifB',23,navy)
    line(left,740,right,740,light,.75)
    draw(left,760,section,'Sans',9,mid)
    draw(right,760,str(n)+'    /    5','SansB',9.2,teal,'right')
    return 108
def close(y):
    print('Space before footer',round(740-y,2));assert y<732;cv.showPage()
def eq(y,txt,size=16.6):return text(y,txt,font='Eq',s=size,lead=size+6,c=navy,center=True)
def label(x,y,t,anchor='left'):draw(x,y,t,'SansB',8.5,mid,anchor,.55)
def dot(x,y,r,c):ink(c);cv.circle(x,H-y,r,stroke=0,fill=1)
def pset(x,y,color):
    for xx in (-5,5):
        for yy in (-5,5): dot(x+xx,y+yy,3.35,color)
y=start(1,'Why twelve?', 'Theorem 1.1 in both papers    /    The calculation concerns ordered equations over the rationals.')
y=text(y,'A 2-Selmer group can have eight elements or sixteen. It can never have twelve. Its size is always a power of two. Yet twelve is the average for the family below.')
y=text(y+8,'The group records information about divisibility by two. Each rational point gives a class. Two points give the same class exactly when their difference is twice a rational point. Some classes can pass every local test without coming from any rational point.')
y=heading(y+11,'Which curves count?')
y=text(y,'Choose four integers <i>a, b, r, s</i>. Mark the points (<i>r</i>, 0) and (<i>s</i>, 0) on the curve')
y=eq(y+5,'<i>y</i>² + (<i>ax</i> + <i>b</i>)<i>y</i> = (<i>x</i> − <i>r</i>)(<i>x</i> − <i>s</i>)(<i>x</i> + <i>r</i> + <i>s</i>).',16)
y=text(y+5,'Each ordered quadruple is a label. Count each label once, omitting singular curves. Labels giving isomorphic curves still count separately. As <i>H</i> grows, take')
y=eq(y+5,'|<i>a</i>| ≤ <i>H</i>,　　　 |<i>b</i>| ≤ <i>H</i>³,　　　 max (|<i>r</i>|, |<i>s</i>|, |<i>r</i> + <i>s</i>|) ≤ <i>H</i>².'.replace('　','&#160;&#160;'),15)
y=text(y+6,'For this ordering, <a href="https://arxiv.org/pdf/2207.03309v2#page=2" color="#036660"><u>Bhargava and Ho</u></a> showed in Theorem 1.1(g) that the upper limit of the average cannot exceed 12. We prove that the limit exists and equals 12.')
y=heading(y+13,'Count in groups of four')
y=text(y,'Write <i>P</i> and <i>Q</i> for the marks. For almost every label as <i>H</i> grows, the identity, <i>P</i>, <i>Q</i> and <i>P</i> + <i>Q</i> give four distinct Selmer classes. Adding those four classes to any one element produces a set of four. Two such sets are either identical or disjoint.')
y+=13
label(left+6,y+12,'LABEL (a, b, r, s)');label(left+149,y+12,'SIZE','center');label(left+198,y+12,'ONE DOT PER ELEMENT');label(right-5,y+12,'EXTRA SETS','right')
line(left,y+19,right,y+19);y+=19
for i,(d,S) in enumerate([(1,4),(5,8),(41,16)]):
    b=y+32*i
    if i==1:rect(left,b,usable,32,'#f3f7f7')
    draw(left+6,b+21,'(0, 0, −'+str(d)+', 0)','Eq',13,navy)
    draw(left+149,b+21,str(S),'SerifB',12,navy,'center')
    for j in range(S//4):pset(left+210+j*39,b+16,teal if j==0 else gold)
    draw(right-33,b+21,str(S//4-1),'SerifB',12,gold,'center')
y+=96;line(left,y,right,y)
y=text(y+6,'The marks give the four teal dots. Each ochre set adds four classes. The worked examples prove the sizes. These three curves illustrate the count without telling us how often each size occurs.',s=9.5,lead=13,font='Sans',c=mid)
y=text(y+11,'The last two rows average <b>eight extra classes</b>, or <b>two extra sets</b> of four. The two proofs use these ways of counting to find the mean over the full family.')
y=eq(y+8,'4 + 8 = 4 + 4 × 2 = 12',18)
close(y)

y=start(2,'How one class can count twice','Detailed proof §§2–3    /    Worked examples pp. 3–4 find all four classes on this particular curve.')
y=text(y,'In the detailed proof we pick one member of each set of four. How can we do that without listing every element of the group?')
y=heading(y+10,'A local test picks one member')
y=text(y,'Take the example (1, 4, −1, 0) on page 3 of the short proof. Modulo 5 the curve has eight points. Their doubles take only two values, so there are four classes modulo doubling. The origin and the three points with <i>y</i> = 0 fall in different classes.')
y=text(y+7,'In general, choose a prime <i>q</i> where the marks give all four possibilities. Each set then has one member that becomes zero at <i>q</i>. For the first set that is the identity. We count the <b>nonzero</b> members picked from the other sets. A second prime rules out rational points of order two.')
y=heading(y+12,'What a finite count misses')
y=text(y,'In either proof, a class can be represented by arrays of sixteen entries. Even allowing integral coordinate changes, several representations can remain. The aim is to give each class one unit of weight in total. Imagine two primes each giving two choices. This leaves four representations.')
y+=11
line(left,y,right,y)
label(left+5,y+18,'CORRECTIONS APPLIED');label(left+271,y+18,'FOUR REPRESENTATIONS','center');label(right-6,y+18,'TOTAL','right');y+=26
for i,(name,part,weight) in enumerate([('At one prime','½','2'),('At both primes','¼','1')]):
    b=y+i*30
    if i:rect(left,b,usable,30,wash)
    draw(left+5,b+19,name,'Sans',10.5,dark)
    for j in range(4):
        draw(left+199+48*j,b+20,part,'Serif',15,navy,'center')
        if j<3:draw(left+223+48*j,b+19,'+','Sans',11,mid,'center')
    draw(right-14,b+20,weight,'SerifB',13,teal if i else gold,'center')
y+=60;line(left,y,right,y)

y=text(y+10,'The table assumes every representation is included. We can simplify the count by keeping just a bounded region of arrays and allowing some weight to go missing.')
y=heading(y+11,'Why can we afford to miss things?')
y=text(y,'We already have an upper bound. To match it, we need to count <i>enough</i> classes. Missing some can only make that task harder. Counting too many could give a false proof.')
y=text(y+7,'A prime beyond the cutoff can change the weight or even rule out a candidate. For this to happen, the square of that prime must divide the discriminant, the integer that detects singular equations.')
y=text(y+7,'What if a few exceptional equations carry a large share of the weight? The short proof and the geometric proof answer this question in different ways.')
close(y)

y=start(3,'One change of coordinates is enough', 'Short proof    /    Lemma 3.1 counts the exceptional orbits. Lemma 5.1 bounds their weights.')
y=text(y,'Suppose one equation in a thousand is exceptional. If each one carries a thousand times the usual weight, they could still change the answer. We need two estimates, one for how rare the equations are and one for how much each can contribute.')
y=heading(y+11,'How rare are the equations?')
y=text(y,'A change of variables puts our equations into a family called <i>D</i><sub>4</sub>. A <a href="https://jtnb.centre-mersenne.org/item/10.5802/jtnb.1349.pdf#page=5" color="#036660"><u>theorem of Oller</u></a> then says that the fraction with a sufficiently large prime square in the discriminant falls at least as fast as a fixed positive power of 1/<i>H</i>.')
y=heading(y+12,'How many different classes can one equation carry?')
y=text(y,'Fix one equation and a reference array. To reach another array with the same equation, allow changes of coordinates that use algebraic numbers such as square roots. There are exactly four such transformations in the symmetry group of the problem.')
y=text(y+7,'Choose just <b>one</b>. Replacing <font name="Math">√</font>2 by −<font name="Math">√</font>2 is a simple example of taking an algebraic conjugate. Every conjugate of our choice must also take the reference array to the same target. There are at most four, so the field generated by our choice has degree at most four.')
y=text(y+7,'Apply a conjugate and then undo the original map. This gives a symmetry of the reference array. Call the identity 0 and the other three A, B and C. List the symmetries in a fixed order, starting with the original compared to itself.')
y+=11
import itertools
labels=['0','A','B','C']
cols=[navy,teal,gold,'#574085']
line(left,y,right,y)
for i,tail in enumerate(itertools.permutations((1,2,3))):
    x=left+i*(usable/6)+7; b=y+8
    for w,a in enumerate((0,)+tail):
        rect(x+w*17.3,b,15.6,19,cols[a])
        draw(x+w*17.3+7.8,b+13,labels[a],'SansB',9.3,'#ffffff','center')
y+=35
line(left,y,right,y)
y=text(y+5,'In degree four, at most 3 × 2 × 1 = 6 lists remain. In lower degrees, take the corresponding initial segments. For example, degree two allows just 0 A, 0 B or 0 C.',font='Sans',s=9.4,lead=13,c=mid)
y=text(y+9,'Suppose two arrays give the same field and list. Undo the first map and apply the second. Under conjugation, the two matching symmetries cancel. So this map between the arrays stays fixed, which means it is rational. Thus <b>each field gives at most six rational orbits</b> on our equation. Only primes dividing the discriminant and a fixed list of exceptions can ramify. A <a href="https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html" color="#036660"><u>field-counting theorem</u></a> then bounds how many such fields there can be.')
y=heading(y+11,'The comparison that settles it')
y=text(y,'For some <i>c</i> &gt; 0 the exceptional fraction is at most a constant times <i>H</i><super>−<i>c</i></super>. After correcting repeated counts, their weight per label grows more slowly than <i>H</i><super><i>c</i>/2</super>. Their product tends to zero.')
close(y)

def vector_diagram(cx,cy):
    def arrow(dx,dy,c):
        x,y=cx+dx,cy-dy
        line(cx,cy,x,y,c,1.7)
        a=math.atan2(dy,dx);obj=cv.beginPath();obj.moveTo(x,H-y)
        for sign in [1,-1]:
            b=a+sign*.4;obj.lineTo(x-8*math.cos(b),H-y-8*math.sin(b))
        obj.close();ink(c);cv.drawPath(obj,stroke=0,fill=1)
    q=math.hypot(51,48);rr=q*math.sqrt(.75)
    cv.setStrokeColor(V('#76b6ac'));cv.setLineWidth(.85);ink(wash)
    cv.circle(cx-39,H-cy,rr,stroke=1,fill=1)
    cv.setStrokeColor(V('#7e92a0'));cv.setDash(3,2)
    cv.circle(cx,H-cy,q,stroke=1,fill=0);cv.setDash()
    line(cx-39,cy,cx,cy,teal,1.25)
    line(cx-39,cy,cx-51,cy-48,gold,.9)
    arrow(78,0,navy);arrow(-51,48,teal);arrow(-27,-48,gold)
    dot(cx,cy,2.6,navy);dot(cx-39,cy,2.7,teal)
    draw(cx+79,cy-9,'P','EqI',15,navy,'center')
    draw(cx-61,cy-45,'Q','EqI',15,teal,'center')
    draw(cx-17,cy+53,'W','EqI',15,gold,'center')
    draw(cx-58,cy+14,'−P/2','EqI',12,teal,'center')
    draw(cx+10,cy+13,'O','EqI',11,mid,'center')

y=start(4,'Why forget a marked point?', 'Geometric supplement §§C–D    /    The change of centre is equation (D.1).')
y=text(y,'The geometric proof avoids the recent field-counting theorem. We change the object we count as the prime grows. First we count arrays, then classes, then equations and finally fields. The most delicate part is the switch from arrays to classes.')
y=heading(y+11,'Sixteen entries become nine')
y=text(y,'Taking a determinant gives a polynomial with nine coefficients. It tells us the curve in a standard form and the position of one marked point. Given a second point, we can recover the label and the class. How many partners could the first point have?')
y=text(y+8,'The third intersection of the marked line gives us a choice. In the geometry of canonical heights we can draw all three points as vectors that add to zero. Keep the longest, <i>P</i>. Let <i>Q</i> be the next longest and <i>W</i> the shortest.')
y+=15
vector_diagram(left+105,y+78)
x=left+212
yy=text(y+4,'Look at the two partners <i>Q</i> and <i>W</i>. Their midpoint is −<i>P</i>/2 because <i>Q</i> + <i>W</i> = −<i>P</i>. The parallelogram identity gives',x=x,w=right-x,s=11.1,lead=16.1)
yy=text(yy+8,'|<i>Q</i> + <i>P</i>/2|² = (|<i>Q</i>|² + |<i>W</i>|²)/2 − |<i>P</i>|²/4',x=x,w=right-x,s=14.5,lead=21,font='Eq',c=navy,center=True)
yy=text(yy,'≤ ¾ |<i>Q</i>|².',x=x,w=right-x,s=16,lead=21,font='Eq',c=navy,center=True)
yy=text(yy+7,'For a fixed upper bound on |<i>Q</i>|, the smaller ball has only three quarters of the original squared radius.',x=x,w=right-x,s=11.1,lead=16.1)
y=max(y+154,yy)+8
y=text(y,'The dashed circle is centred at the origin. The shaded disk is centred at −P/2. This picture uses heights. On the elliptic curve itself the three points are collinear.',s=9.4,lead=13.3,font='Sans',c=mid)
y=heading(y+13,'How the smaller ball pays for the lost information')
y=text(y,'In a suitable group of candidate points, two different points have to stay a certain distance apart. Moving the centre leaves those distances unchanged. The smaller ball limits how many points can fit.')
y=text(y+7,'For the range where we use this trick, the partner count grows at most as a constant times <i>H</i><super>0.43</super>. The same estimate without moving the centre gives an exponent of 0.925. Only the smaller exponent leaves enough room for the count of nine-coefficient forms.')
close(y)

y=start(5,'From a lower bound to an exact mean','The last step    /    Short proof §6 and detailed proof §3')
y=text(y,'How many arrays does the finite count find? As in counting lattice points in a box, the volume gives the scale. Congruences give the fraction to keep.')
y=heading(y+11,'Where does eight come from?')
y=text(y,'The detailed proof computes one real volume for each of four directions in the array. The prime factors cancel these volumes, except for an extra factor of eight at the prime two.')
y=eq(y+6,'<font color="#036660">8</font> × (π² / 6)⁴ × <font name="Math">∏</font><sub><i>p</i></sub> (1 − 1/<i>p</i>²)⁴ = <b>8</b>',17)
y=text(y+6,'The product runs over the primes. The short proof uses the full <b>eight</b>. In the detailed proof the four local possibilities at <i>q</i> have equal weight. Keeping only zero leaves <b>8 / 4 = 2</b>. Excluding the identity costs a negligible amount.')
y=heading(y+12,'The order of the limits matters')
y+=2
for i,(name,desc) in enumerate([
    ('Grow the box','Count larger and larger labels. Keep the list of primes and the scaled region of arrays fixed.'),
    ('Test more primes','Extend the list. The weight we may have counted twice becomes negligible.'),
    ('Enlarge the region','Recover as much of the limiting real volume as we wish. The lower bound approaches two extra sets per label.')]):
    y0=y+49*i
    if i%2==0:rect(left,y0,usable,49,wash)
    draw(left+9,y0+29,str(i+1),'SerifB',13,teal)
    draw(left+31,y0+29,name,'SansB',10.4,navy)
    end=text(y0+9,desc,x=left+158,w=usable-168,font='Sans',s=10.2,lead=14.1)
    assert end<=y0+47
y+=147
y=heading(y+14,'A lower bound leaves no room for an excess')
y=text(y,'The tests on page 2 work on a fraction of labels arbitrarily close to one. The rest contribute a nonnegative amount. This gives a lower limit of at least 4 + 4 × 2. Bhargava and Ho give the matching upper bound.')
y=text(y+8,'The argument also works inside any fixed set of remainders and on its complement. The two lower bounds already add up to the upper bound. Every nonempty set of allowed remainders therefore has the same mean.')
y+=14
line(left,y,right,y,light,.9)
y=text(y+9,'Lean proves the mean without the new field count. For the precise scope see §7 of the short proof and §10 of the detailed proof. Separate Lean files check several steps in the shorter arguments.',font='SansB',s=9.7,lead=13.2,c=teal)
y=text(y+6,'Justin Sublette directed the research and built Apeiros. ChatGPT Astra 6.3 agents developed the proof, the Lean formalization and this guide.',font='Sans',s=9.5,lead=13,c=mid)
close(y)
cv.save()
