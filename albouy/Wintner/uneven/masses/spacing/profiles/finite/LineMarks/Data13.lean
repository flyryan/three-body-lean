module

public import LineMarks.Response

@[expose] public section
namespace LineMarks
noncomputable section
open LineDigits Pack
variable {F : Type} [CommRing F]

set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

def data13_0_0 := lit 649971941291220365475840 +
    (-lit 2256613999518227682557952)*n +
    (-lit 2007382110852478314479616)*n*n +
    lit 66232397365181209903104*n*n*n +
    (-lit 2051647627321546018652160)*k +
    lit 3174291173829122690383872*k*n +
    (-lit 1735256942595847175012352)*k*n*n +
    (-lit 757916224474628537450496)*k*k +
    lit 5572279615460487714570240*k*k*n +
    (-lit 373247159126260363296768)*k*k*n*n +
    (-lit 280536105253005554614272)*k*k*k +
    lit 2399022350143999929483264*k*k*k*n +
    (-lit 850802449512872401698816)*k*k*k*k +
    lit 321037419602506451779584*k*k*k*k*n +
    (-lit 407527125698421876326400)*k*k*k*k*k +
    (-lit 52429363899521298333696)*k*k*k*k*k*k

def at_data13_0_0 (x y : F) := read x y 0 data13_0_0

@[simp] lemma fix_data13_0_0 (x y z : F) :
    read x y z data13_0_0 = at_data13_0_0 x y := by
  simp [data13_0_0,at_data13_0_0]

def data13_0_1 := (-lit 8711221321777077886648320) +
    lit 39295839680256691515949056*n +
    lit 24271035139692103414579200*n*n +
    lit 17755198760855029615165440*k +
    (-lit 11436706688093726743461888)*k*n +
    lit 4020903049400119619223552*k*k +
    (-lit 77735369882965282803154944)*k*k*n +
    (-lit 8500524372063166459281408)*k*k*k +
    lit 15478236779756228481908736*k*k*k*k

def at_data13_0_1 (x y : F) := read x y 0 data13_0_1

@[simp] lemma fix_data13_0_1 (x y z : F) :
    read x y z data13_0_1 = at_data13_0_1 x y := by
  simp [data13_0_1,at_data13_0_1]

def data13_0_2 := (-lit 429583957671334769338613760) +
    lit 1767025211955615654897254400*n +
    lit 90852375969984890001162240*k +
    (-lit 317071114390162157894369280)*k*k

def at_data13_0_2 (x y : F) := read x y 0 data13_0_2

@[simp] lemma fix_data13_0_2 (x y z : F) :
    read x y z data13_0_2 = at_data13_0_2 x y := by
  simp [data13_0_2,at_data13_0_2]

theorem data13_0 : same 13 0 (
    data13_0_0 +
    data13_0_1*w +
    data13_0_2*w*w +
    ((-lit 1090624023100284418916352000))*w*w*w) := by decide +kernel

def data13_2_0 := lit 60071396860962747187200 +
    lit 390410653005512385232896*n +
    lit 4571499767534263707107328*n*n +
    (-lit 119260592597938754027520)*n*n*n +
    (-lit 1726600965033917669179392)*k +
    (-lit 12605463001546850020884480)*k*n +
    lit 3470362677132067810050048*k*n*n +
    lit 711558909813923159998464*k*k +
    (-lit 13072390261461675518459904)*k*k*n +
    lit 648704529172593962385408*k*k*n*n +
    lit 4131019492233661089054720*k*k*k +
    (-lit 4462864656563147674484736)*k*k*k*n +
    lit 2869988626694552407769088*k*k*k*k +
    (-lit 503600998469452330696704)*k*k*k*k*n +
    lit 760451471190612907130880*k*k*k*k*k +
    lit 70771820009756861399040*k*k*k*k*k*k

def at_data13_2_0 (x y : F) := read x y 0 data13_2_0

@[simp] lemma fix_data13_2_0 (x y z : F) :
    read x y z data13_2_0 = at_data13_2_0 x y := by
  simp [data13_2_0,at_data13_2_0]

def data13_2_1 := (-lit 4404154794700309008482304) +
    (-lit 36967290510646021246156800)*n +
    (-lit 42985587843770571162648576)*n*n +
    lit 19668751069068468953284608*k +
    lit 101440876814118133589606400*k*n +
    lit 4009179765753123459563520*k*k +
    lit 117983967105904647660896256*k*k*n +
    (-lit 41839116965299005406838784)*k*k*k +
    (-lit 20248844060589399516119040)*k*k*k*k

def at_data13_2_1 (x y : F) := read x y 0 data13_2_1

@[simp] lemma fix_data13_2_1 (x y z : F) :
    read x y z data13_2_1 = at_data13_2_1 x y := by
  simp [data13_2_1,at_data13_2_1]

def data13_2_2 := (-lit 422152941763988138911334400) +
    (-lit 2446080437002399432373698560)*n +
    lit 477116370952759837458432000*k +
    lit 495918408892540892951347200*k*k

def at_data13_2_2 (x y : F) := read x y 0 data13_2_2

@[simp] lemma fix_data13_2_2 (x y z : F) :
    read x y z data13_2_2 = at_data13_2_2 x y := by
  simp [data13_2_2,at_data13_2_2]

theorem data13_2 : same 13 2 (
    data13_2_0 +
    data13_2_1*w +
    data13_2_2*w*w +
    ((-lit 1255575534188604596158464000))*w*w*w) := by decide +kernel

def data13_4_0 := lit 148056885297697259520 +
    (-lit 153477717296840441856)*n +
    (-lit 218317287672262950912)*n*n +
    lit 6690846453037793280*n*n*n +
    lit 270443308520671543296*k +
    lit 298464050875729969152*k*n +
    (-lit 158776226235902066688)*k*n*n +
    lit 56753874009575129088*k*k +
    lit 397643856500421033984*k*k*n +
    (-lit 29431127118138310656)*k*k*n*n +
    (-lit 67797996273546559488)*k*k*k +
    lit 142282965958074040320*k*k*k*n +
    (-lit 35091448247932157952)*k*k*k*k +
    lit 16032645659228110848*k*k*k*k*n +
    (-lit 6022159325479305216)*k*k*k*k*k +
    (-lit 350674250417307648)*k*k*k*k*k*k

def at_data13_4_0 (x y : F) := read x y 0 data13_4_0

@[simp] lemma fix_data13_4_0 (x y z : F) :
    read x y z data13_4_0 = at_data13_4_0 x y := by
  simp [data13_4_0,at_data13_4_0]

def data13_4_1 := (-lit 141532523309039616) +
    lit 2802325623504352837632*n +
    lit 2313295762980417306624*n*n +
    (-lit 937131653539427254272)*k +
    (-lit 1855184309571104538624)*k*n +
    (-lit 1467089778304931069952)*k*k +
    (-lit 4683162257449065381888)*k*k*n +
    lit 379802573787113717760*k*k*k +
    lit 436883372646680494080*k*k*k*k

def at_data13_4_1 (x y : F) := read x y 0 data13_4_1

@[simp] lemma fix_data13_4_1 (x y z : F) :
    read x y z data13_4_1 = at_data13_4_1 x y := by
  simp [data13_4_1,at_data13_4_1]

def data13_4_2 := (-lit 259473096170468089528320) +
    lit 132719655207212773539840*n +
    lit 261445788172402588385280*k +
    (-lit 76211468667308904284160)*k*k

def at_data13_4_2 (x y : F) := read x y 0 data13_4_2

@[simp] lemma fix_data13_4_2 (x y z : F) :
    read x y z data13_4_2 = at_data13_4_2 x y := by
  simp [data13_4_2,at_data13_4_2]

theorem data13_4 : same 13 4 (
    data13_4_0 +
    data13_4_1*w +
    data13_4_2*w*w +
    (lit 1136740111776095404032000)*w*w*w) := by decide +kernel

def data13_5_0 := (-lit 175709699869633413120) +
    (-lit 118457998341820121088)*n +
    lit 32635272971396579328*n*n +
    (-lit 125387844353997668352)*k +
    (-lit 271312634038292840448)*k*n +
    lit 11458725640421769216*k*n*n +
    lit 216451236863586336768*k*k +
    (-lit 146775515064893964288)*k*k*n +
    lit 243161322697456091136*k*k*k +
    (-lit 22635949169603248128)*k*k*k*n +
    lit 80380057313555251200*k*k*k*k +
    lit 8625386299764768768*k*k*k*k*k

def at_data13_5_0 (x y : F) := read x y 0 data13_5_0

@[simp] lemma fix_data13_5_0 (x y z : F) :
    read x y z data13_5_0 = at_data13_5_0 x y := by
  simp [data13_5_0,at_data13_5_0]

def data13_5_1 := lit 642352234217556934656 +
    lit 836471140104856928256*n +
    lit 2412093968435160023040*k +
    lit 3024145782334707204096*k*n +
    (-lit 1339509763220944453632)*k*k +
    (-lit 2766671722885429592064)*k*k*k

def at_data13_5_1 (x y : F) := read x y 0 data13_5_1

@[simp] lemma fix_data13_5_1 (x y z : F) :
    read x y z data13_5_1 = at_data13_5_1 x y := by
  simp [data13_5_1,at_data13_5_1]

def data13_5_2 := (-lit 146666013792231153991680) +
    lit 108643734896521594798080*k

def at_data13_5_2 (x y : F) := read x y 0 data13_5_2

@[simp] lemma fix_data13_5_2 (x y z : F) :
    read x y z data13_5_2 = at_data13_5_2 x y := by
  simp [data13_5_2,at_data13_5_2]

theorem data13_5 : same 13 5 (
    data13_5_0 +
    data13_5_1*w +
    data13_5_2*w*w) := by decide +kernel

end

end LineMarks
