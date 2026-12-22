"""Derive Lean proof scripts for the 25 contact modules from the two vector equations.

By default this module writes nothing. The 'sources' iterator yields one original
Lean module at a time. All coefficients and previous-term choices are computed.
"""
from pathlib import Path
from vectors import expressions,summands

# Each letter denotes a scalar product. The other entries are shifted forces
# or coefficients of inverse cubes. This specifies the old file boundaries.
all_fields='tiltF recoilF outerF h i j low a d p coreF e f g b c sqMean sqDiff mean drift'
far='recoilF outerF j g c'
late='tiltF recoilF outerF h j low a g c'
core='d p coreF'
mixed='i e f b'
mean='sqMean mean'
diff='sqDiff drift'
xy=f'tiltF recoilF outerF h j low a {core} g c {mean}'
sections={
  'One':{1:all_fields},
  'Two':{2:f'tiltF recoilF outerF j low {core} e f g b c sqMean sqDiff mean drift',
         3:f'tiltF recoilF outerF h i low a {core} e b c sqMean sqDiff mean drift'},
  'Four':{4:all_fields},
  'Five':{n:f'tiltF recoilF outerF h '+('j ' if n==5 else '')+
              f'low a {core} g c sqMean sqDiff mean drift' for n in (5,6)},
  'Seven':{7:xy,8:xy},'Nine':{9:late,10:late},'Eleven':{11:far,12:far},'Thirteen':{13:far,14:far},
  'OddLow':{5:mixed,7:mixed+' '+diff},
  'OddHigh':{9:core+' '+diff,11:'tiltF h low a '+core+' '+mean},
  'OddEnd':{13:'tiltF h low a',15:'recoilF',17:far},
  'Even1':{6:mixed,8:diff,9:mean,10:core+' '+mean,12:'tiltF h low'},
  'Even2':{12:'a',15:'outerF j g c',16:far},
  'Eighteen1':{8:mixed,10:diff,12:core+' sqMean'},
  'Eighteen2':{12:'mean',14:'tiltF h low a'},
  'Eighteen3':{18:far},
  'Nineteen1':{9:mixed,11:diff,13:core+' '+mean},
  'Nineteen2':{15:'tiltF h low a',19:'recoilF outerF'},
  'Nineteen3':{19:'j g c'},
  'Twenty1':{10:mixed,12:diff,14:'d'},
  'Twenty2':{14:'p coreF '+mean},
  'Twenty3':{16:'tiltF h low'},
  'Twenty4':{16:'a',20:'recoilF'},
  'Twenty5':{20:'outerF j g'},
  'Twenty6':{20:'c'}}

# Pointwise inputs at the current order; the delayed inputs come just below.
direct={'h':'','i':'','j':'','a':'h low tiltF','d':'a','p':'a','coreF':'a low',
        'e':'i coreF tiltF','f':'i recoilF outerF','g':'j recoilF outerF','b':'e f',
        'c':'g','sqMean':'c','mean':'sqMean','drift':'sqDiff'}
lag={'tiltF':[(4,'drift')],'recoilF':[(8,'drift')],'outerF':[(6,'mean')],
     'low':[(6,'mean'),(6,'drift')],'sqMean':[(4,'a')],'sqDiff':[(4,'a'),(2,'b')]}
# Ordered pairs in each convolution, omitting both endpoints.
products={'h':'coreF d tiltF e','i':'coreF f tiltF g recoilF d outerF e',
          'j':'recoilF f outerF g','low':'a p','a':'coreF a tiltF b','p':'a p',
          'e':'coreF b tiltF c','f':'recoilF a outerF b','g':'recoilF b outerF c',
          'mean':'sqMean mean sqDiff drift','drift':'sqMean drift sqDiff mean sqDiff drift'}
initial={'a0':'a₀','b0':'b₀','mean0':'mean₀','drift0':'drift₀','a2':'a₂',
         'i2':'i₂','f3':'f₃','g3':'g₃','j6':'j₆'}
plain={'outerF'+str(i) for i in range(1,6)} | {'sqDiff1'}
# The old norm_num calls already close these nonzero cases.
by_norm=set('sqMean9 outerF6 sqMean4 f5 d2 coreF2 b2 sqDiff2 b3 c3 sqMean3 mean3'.split())

def dependencies(t,n,known):
    def item(u,i):return u+str(i)
    for u in direct.get(t,'').split():yield item(u,n)
    for j,u in lag.get(t,()):
        if j<=n:yield item(u,n-j)
    fields=iter(products.get(t,'').split())
    for u,v in zip(fields,fields):
        for i in range(1,n):
            x,y=item(u,i),item(v,n-i)
            # If both factors vanish we need only one. Prefer the earlier order,
            # then the weighted mean on a tie, then the left factor.
            first=i<n-i or (2*i==n and v!='mean')
            if known.get(x)==0 and (first or known.get(y)!=0):yield x
            elif known.get(y)==0:yield y
            else:
                yield x
                yield y

def law(t):
    if t in ('sqMean','sqDiff'):return 'Rows.'+t
    if t=='outerF':return 'outer_step'
    head={'coreF':'diagonal','p':'first_cube'}.get(t,t.removesuffix('F')+'_step')
    tests=2 if t in ('i','j','a','f','g') else 0 if t in ('d','tiltF','recoilF','low') else 1
    return 'l.'+head+' (by decide)'*tests

def arguments(t,n,known):
    if t in lag:yield 'offset'
    if t in ('mean','drift'):yield 'Rows.adjust'+('Mean' if t=='mean' else 'Diff')
    if t in products:
        yield 'correction' if t in ('mean','drift','low','p') else 'mid'
        yield 'Finset.sum_range_succ'
    for name in dict.fromkeys(dependencies(t,n,known)):
        assert name in known,(t,n,name)
        yield ('' if name in plain else 'l.')+initial.get(name,name)

def wrap(parts,sep,first,rest,pad):
    out=[];line=''
    for item in parts:
        if line and len(line)+len(sep)+len(item)>(first if not out else rest):
            out.append(line+sep)
            line=''
        line+=(sep if line else '')+item
    return ('\n'+' '*pad).join(out+[line])

def lemma(t,n,poly,known,high):
    name=t+str(n)
    h=''
    if high and len(poly)>=15:
        steps=2400000 if len(poly)>=55 else 1400000
        if len(poly)>=40:h='set_option maxRecDepth 3600 in\n'
        h+=f'set_option maxHeartbeats {steps} in\n'
    if name in plain:h+='omit l in\n'
    mass=' m' if len(t)>1 else ''
    formula=wrap(summands(poly),'',74,68,6)
    h+=f'lemma {name} : v₀.{t}{mass} {n} ='+(' ' if len(formula)<=40 else '\n    ')+formula
    args=wrap(arguments(t,n,known),',',83,79,4)
    return h+f' := by\n  rw [{law(t)}]\n  norm_num [{args}]'+('\n  ring' if poly and name not in by_norm else '')

def sources():
    prefix=Path(__file__).with_name('prefix.lean.in').read_text()
    suffix=''.join('\nend '+n+'\n' for n in ('Reduced','ContactSeries','Impact','Tidal.LongRange','ThreeBody.Space'))
    row=expressions()
    known={n:int(n not in ('drift0','i2')) for n in initial}
    previous='SeriesModes';high=False
    for section,blocks in sections.items():
        if section=='Even1':high=True
        title='Higher coefficients of' if high else 'Coefficient elimination for'
        text=prefix.replace('%IMPORT%',previous).replace('%TITLE%',title)
        articles=[]
        for n,fields in blocks.items():
            for t in fields.split():
                poly=row(t,n)
                articles.append(lemma(t,n,poly,known,high))
                key=t+str(n)
                assert key not in known
                known[key]=len(poly)
        previous='Row'+section
        yield section,text+'\n\n'.join(articles)+'\n'+suffix
    assert len(known)==len(initial)+291
