module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Octahedron.CholeskyNat
public import Octahedron.HermiteFourier
public import Octahedron.CohnElkies
public import Octahedron.Kronecker
public import Octahedron.GramCore

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Octahedron.WitnessData

Exact integer-scaled even-Hermite and monomial witness data (`SCALE_Q = 2^83 * 3 * 5^14`),
constructing `witnessTerms` for `evalHerm3D` / `evalHerm3DHat`, together with exact `SNat`
evaluators, `IsEvenPoly3 15`, `S₃`-symmetry, and `IsEvenIntPolyL1 15` bounds.

Zero `native_decide`, zero floating-point arithmetic, zero `sorry`.
-/

@[expose] public section

namespace Octahedron

open scoped BigOperators

/-- Common exact integer scale `2^83 * 3 * 5^14 = 3 * 2^68 * 10^14`. -/
def SCALE_Q : Nat := 177088743107611695513600000000000000

/-- Distinct `S₃`-orbit triples of `(k1, k2, k3)`. -/
def orbitTriples (k1 k2 k3 : Nat) : List (Nat × Nat × Nat) :=
  if Nat.beq k1 k2 then
    if Nat.beq k2 k3 then [(k1, k2, k3)]
    else [(k1, k1, k3), (k1, k3, k1), (k3, k1, k1)]
  else if Nat.beq k2 k3 then
    [(k1, k2, k2), (k2, k1, k2), (k2, k2, k1)]
  else
    [(k1, k2, k3), (k1, k3, k2), (k2, k1, k3), (k2, k3, k1), (k3, k1, k2), (k3, k2, k1)]

/-- 174 exact integer-scaled even-Hermite orbit coefficients `SCALE_Q * c_even_herm_Q / (D_2k1 D_2k2 D_2k3)`. -/
noncomputable def hermOrbitData : List (SNat × Nat × Nat × Nat) :=
[
  (SNat.p 192352627760237535113813031767408640, 0, 0, 0),
  (SNat.p 1403846215663307791022393568575488, 1, 0, 0),
  (SNat.m 12689098367504165753108158078976, 2, 0, 0),
  (SNat.m 1169359612047569698441517753958400, 1, 1, 0),
  (SNat.m 8877501971107442707733567270912, 3, 0, 0),
  (SNat.m 61907826353733184121877693923328, 2, 1, 0),
  (SNat.m 323633627331520791561227675762688, 1, 1, 1),
  (SNat.m 86776445957121951245281912832, 4, 0, 0),
  (SNat.p 343009236444855951326653513728, 3, 1, 0),
  (SNat.p 7039006107143129929595664465920, 2, 2, 0),
  (SNat.p 18099882631103733426461389750272, 2, 1, 1),
  (SNat.m 1005659192322583775880717312, 5, 0, 0),
  (SNat.p 28763044535481429655121018880, 4, 1, 0),
  (SNat.p 74989584673557659363450880000, 3, 2, 0),
  (SNat.m 199440404186446544020395196416, 3, 1, 1),
  (SNat.p 148328160003648460899094855680, 2, 2, 1),
  (SNat.p 123755995031694021273831936, 6, 0, 0),
  (SNat.m 120595463192178954979803136, 5, 1, 0),
  (SNat.m 1611837830013166038374367232, 4, 2, 0),
  (SNat.p 3414922514615739598036631552, 4, 1, 1),
  (SNat.m 12139553629733135149889028096, 3, 3, 0),
  (SNat.m 29176163670768931326833639424, 3, 2, 1),
  (SNat.m 73027748731332719149622231040, 2, 2, 2),
  (SNat.m 2892622670763479723944704, 7, 0, 0),
  (SNat.p 6389843635255593571995648, 6, 1, 0),
  (SNat.m 58743944271043925325692928, 5, 2, 0),
  (SNat.p 8226219366799106939240448, 5, 1, 1),
  (SNat.m 94941129610065188070727680, 4, 3, 0),
  (SNat.m 183191249168769663486107648, 4, 2, 1),
  (SNat.p 1045774184403063496015339520, 3, 3, 1),
  (SNat.p 212068811352674244566188032, 3, 2, 2),
  (SNat.p 56710624278386307656320, 8, 0, 0),
  (SNat.m 492975755949409506652160, 7, 1, 0),
  (SNat.p 1332343894978768435167232, 6, 2, 0),
  (SNat.p 742336874788952462565376, 6, 1, 1),
  (SNat.p 2954877778695319879892992, 5, 3, 0),
  (SNat.p 2688618800968255359406080, 5, 2, 1),
  (SNat.p 13234951046482983203233792, 4, 4, 0),
  (SNat.p 33419574425919668358156288, 4, 3, 1),
  (SNat.p 102472074413362299123138560, 4, 2, 2),
  (SNat.p 173721772899256982852337664, 3, 3, 2),
  (SNat.m 877242611152795071936, 9, 0, 0),
  (SNat.p 5169782063062609915904, 8, 1, 0),
  (SNat.m 39280023972756600918016, 7, 2, 0),
  (SNat.m 106932168211738790727680, 7, 1, 1),
  (SNat.p 55966954220329466351616, 6, 3, 0),
  (SNat.p 199645958277801453398016, 6, 2, 1),
  (SNat.m 80412607475962945005568, 5, 4, 0),
  (SNat.m 288702390131134863394816, 5, 3, 1),
  (SNat.m 942855649334455669424128, 5, 2, 2),
  (SNat.m 2388886421258820241950720, 4, 4, 1),
  (SNat.m 6998609063538806497509376, 4, 3, 2),
  (SNat.m 16048700499632038275710976, 3, 3, 3),
  (SNat.p 50985470617118304, 10, 0, 0),
  (SNat.m 67717621420231173120, 9, 1, 0),
  (SNat.p 249326987202096154112, 8, 2, 0),
  (SNat.p 3428034071895430496256, 8, 1, 1),
  (SNat.m 3622498360384352776192, 7, 3, 0),
  (SNat.m 3052212719023904777216, 7, 2, 1),
  (SNat.m 4883616083445616454656, 6, 4, 0),
  (SNat.m 3757861159007269274624, 6, 3, 1),
  (SNat.m 23506438801900169396224, 6, 2, 2),
  (SNat.m 11095822397194832105472, 5, 5, 0),
  (SNat.p 8942577455681577755648, 5, 4, 1),
  (SNat.m 9665660596279191158784, 5, 3, 2),
  (SNat.p 129911267013628019965952, 4, 4, 2),
  (SNat.p 307734924397647718449152, 4, 3, 3),
  (SNat.p 28839942548654512, 11, 0, 0),
  (SNat.m 26722160066838272, 10, 1, 0),
  (SNat.m 17113262670692585472, 9, 2, 0),
  (SNat.m 18705164424349573120, 9, 1, 1),
  (SNat.p 20224479619099896064, 8, 3, 0),
  (SNat.p 108196602242834786304, 8, 2, 1),
  (SNat.m 51233308793943621120, 7, 4, 0),
  (SNat.p 71726717976140073472, 7, 3, 1),
  (SNat.m 6919794696831795200, 7, 2, 2),
  (SNat.m 26374702813469432832, 6, 5, 0),
  (SNat.p 788207166716910907904, 6, 4, 1),
  (SNat.p 1082011024495103918080, 6, 3, 2),
  (SNat.p 1143588680840082300416, 5, 5, 1),
  (SNat.p 1400321780136241053696, 5, 4, 2),
  (SNat.p 1162477770343892549632, 5, 3, 3),
  (SNat.m 2691733446828300140544, 4, 4, 3),
  (SNat.p 1207999682717192, 12, 0, 0),
  (SNat.p 4705807667193344, 11, 1, 0),
  (SNat.p 150516689156784128, 10, 2, 0),
  (SNat.p 38576660573528064, 10, 1, 1),
  (SNat.m 188999919491313664, 9, 3, 0),
  (SNat.m 1934999422211129344, 9, 2, 1),
  (SNat.p 2588053815676050304, 8, 4, 0),
  (SNat.p 3323879877981974528, 8, 3, 1),
  (SNat.m 3850691894677405696, 8, 2, 2),
  (SNat.p 3805105657379769344, 7, 5, 0),
  (SNat.p 2158565327895939840, 7, 4, 1),
  (SNat.p 12892885713245380608, 7, 3, 2),
  (SNat.p 3529805468145924096, 6, 6, 0),
  (SNat.p 922285430225725184, 6, 5, 1),
  (SNat.m 60904627388974157824, 6, 4, 2),
  (SNat.m 46362483572603715584, 6, 3, 3),
  (SNat.m 101634311645153730560, 5, 5, 2),
  (SNat.m 72131184066860302336, 5, 4, 3),
  (SNat.m 75969377681932419072, 4, 4, 4),
  (SNat.m 30980117004620, 13, 0, 0),
  (SNat.p 197083742855232, 12, 1, 0),
  (SNat.p 2053579083247616, 11, 2, 0),
  (SNat.m 1850077124300800, 11, 1, 1),
  (SNat.p 5799748436105216, 10, 3, 0),
  (SNat.m 5522579424772096, 10, 2, 1),
  (SNat.p 4812379377766400, 9, 4, 0),
  (SNat.p 3689738579918848, 9, 3, 1),
  (SNat.m 83650825174736896, 9, 2, 2),
  (SNat.p 40954347950373952, 8, 5, 0),
  (SNat.m 267224152142301696, 8, 4, 1),
  (SNat.m 343178896666218496, 8, 3, 2),
  (SNat.p 11861575131414272, 7, 6, 0),
  (SNat.m 239055150215969152, 7, 5, 1),
  (SNat.m 281903384157796352, 7, 4, 2),
  (SNat.m 92036815436398592, 7, 3, 3),
  (SNat.m 692216844094926976, 6, 6, 1),
  (SNat.m 349060445037758464, 6, 5, 2),
  (SNat.p 673238972079083520, 6, 4, 3),
  (SNat.p 375082373192671232, 5, 5, 3),
  (SNat.p 7257900389992562688, 5, 4, 4),
  (SNat.p 181190835502, 14, 0, 0),
  (SNat.m 3361612902848, 13, 1, 0),
  (SNat.m 13552916061696, 12, 2, 0),
  (SNat.m 7342455708672, 12, 1, 1),
  (SNat.m 29815165778944, 11, 3, 0),
  (SNat.p 85962415792128, 11, 2, 1),
  (SNat.m 150944727938048, 10, 4, 0),
  (SNat.m 358538139058176, 10, 3, 1),
  (SNat.p 1225002246336512, 10, 2, 2),
  (SNat.m 821823242231808, 9, 5, 0),
  (SNat.m 829882150813696, 9, 4, 1),
  (SNat.m 1625565209894912, 9, 3, 2),
  (SNat.m 1362884830919392, 8, 6, 0),
  (SNat.m 4604123938335232, 8, 5, 1),
  (SNat.p 7606400289399808, 8, 4, 2),
  (SNat.m 883094162661376, 8, 3, 3),
  (SNat.m 931116476856576, 7, 7, 0),
  (SNat.p 597704309177664, 7, 6, 1),
  (SNat.p 25842559155041280, 7, 5, 2),
  (SNat.p 30175193474643968, 7, 4, 3),
  (SNat.p 38831106048876544, 6, 6, 2),
  (SNat.p 52571245729019904, 6, 5, 3),
  (SNat.m 9463560069480448, 6, 4, 4),
  (SNat.m 148807200768000000, 5, 5, 4),
  (SNat.m 822805353, 15, 0, 0),
  (SNat.p 1403849232, 14, 1, 0),
  (SNat.m 419540419584, 13, 2, 0),
  (SNat.m 111362601472, 13, 1, 1),
  (SNat.m 1018000730880, 12, 3, 0),
  (SNat.m 547244916736, 12, 2, 1),
  (SNat.m 4719894009600, 11, 4, 0),
  (SNat.m 3439400427520, 11, 3, 1),
  (SNat.p 3623071086592, 11, 2, 2),
  (SNat.m 12905559638784, 10, 5, 0),
  (SNat.p 3863248551936, 10, 4, 1),
  (SNat.m 795440599040, 10, 3, 2),
  (SNat.m 19181652161280, 9, 6, 0),
  (SNat.p 24564420861952, 9, 5, 1),
  (SNat.p 221716394561536, 9, 4, 2),
  (SNat.p 71500887134208, 9, 3, 3),
  (SNat.m 15113819028432, 8, 7, 0),
  (SNat.p 65899775232896, 8, 6, 1),
  (SNat.m 68421445837312, 8, 5, 2),
  (SNat.m 53116768787456, 8, 4, 3),
  (SNat.p 3069110003936, 7, 7, 1),
  (SNat.m 165759383279616, 7, 6, 2),
  (SNat.m 1000257464937472, 7, 5, 3),
  (SNat.m 2970878535024640, 7, 4, 4),
  (SNat.m 1831805747675136, 6, 6, 3),
  (SNat.m 2907219334692864, 6, 5, 4),
  (SNat.m 3914811096563712, 5, 5, 5)
]

/-- 174 exact integer-scaled monomial orbit coefficients `SCALE_Q * g_tilde_raw_Q / |orbit|`. -/
noncomputable def monomOrbitData : List (SNat × Nat × Nat × Nat) :=
[
  (SNat.p 188766741425564253065994293288632320, 0, 0, 0),
  (SNat.m 34555540896911563032547099022458880, 1, 0, 0),
  (SNat.p 56286006158715627292109856619626496, 2, 0, 0),
  (SNat.p 178685622503385672141280855470374912, 1, 1, 0),
  (SNat.m 30119206102286509286742723521413120, 3, 0, 0),
  (SNat.m 104017425966897155763650956219121664, 2, 1, 0),
  (SNat.m 768697927991680098282583748216094720, 1, 1, 1),
  (SNat.p 20876892916802003365171082330898432, 4, 0, 0),
  (SNat.p 21640262374983687456427236682366976, 3, 1, 0),
  (SNat.p 89780084985359794618268367831695360, 2, 2, 0),
  (SNat.p 535006743359401249154442809931988992, 2, 1, 1),
  (SNat.m 9818463880768164867315050072768512, 5, 0, 0),
  (SNat.m 7552331435895328923622905881821184, 4, 1, 0),
  (SNat.m 48521810926967023734059875744874496, 3, 2, 0),
  (SNat.m 213863049154917708345834630438453248, 3, 1, 1),
  (SNat.m 600515712666462958436540557452902400, 2, 2, 1),
  (SNat.p 3358636483660445923868190460346368, 6, 0, 0),
  (SNat.p 2447537965862155749465993783541760, 5, 1, 0),
  (SNat.p 19850793883221622832965659421310976, 4, 2, 0),
  (SNat.p 40421431290804753127033842125766656, 4, 1, 1),
  (SNat.p 27003817076736902677560190247632896, 3, 3, 0),
  (SNat.p 220901542445955115366300198591528960, 3, 2, 1),
  (SNat.p 733937906574905171071168213124382720, 2, 2, 2),
  (SNat.m 892640594312069462345266495488000, 7, 0, 0),
  (SNat.m 794203881093090270723229347741696, 6, 1, 0),
  (SNat.m 8011177279342561208968228500406272, 5, 2, 0),
  (SNat.m 10813962511903987444046429197172736, 5, 1, 1),
  (SNat.m 11805241681990032744287832918458368, 4, 3, 0),
  (SNat.m 33881597282110003727583826973556736, 4, 2, 1),
  (SNat.m 100479304126448622964367059608141824, 3, 3, 1),
  (SNat.m 254704207669450741081031609591791616, 3, 2, 2),
  (SNat.p 179690797481632949908713437659136, 8, 0, 0),
  (SNat.p 147273698845659580677418611900416, 7, 1, 0),
  (SNat.p 2903270357586871739057459188203520, 6, 2, 0),
  (SNat.p 2998927794293231834597019361476608, 6, 1, 1),
  (SNat.p 4181865069499408387006500997955584, 5, 3, 0),
  (SNat.p 6011683049194322421872497835114496, 5, 2, 1),
  (SNat.p 5932261973732802982398368967294976, 4, 4, 0),
  (SNat.p 28248478784660494980647500690489344, 4, 3, 1),
  (SNat.p 60140923515783016149186665114501120, 4, 2, 2),
  (SNat.p 109564092701399857378690781547593728, 3, 3, 2),
  (SNat.m 26143939060457275581029026889728, 9, 0, 0),
  (SNat.m 19600447148595194318883079061504, 8, 1, 0),
  (SNat.m 704008832671776458077879708680192, 7, 2, 0),
  (SNat.m 521119718247138684627099842510848, 7, 1, 1),
  (SNat.m 1257066959035271591348887844028416, 6, 3, 0),
  (SNat.m 767393439424138561429990467960832, 6, 2, 1),
  (SNat.m 1669483838848575357515068812034048, 5, 4, 0),
  (SNat.m 5635317457059027587195922540396544, 5, 3, 1),
  (SNat.m 14359115483423437488393863844331520, 5, 2, 2),
  (SNat.m 10228321182691676438415064707366912, 4, 4, 1),
  (SNat.m 36329535617935122842394389836201984, 4, 3, 2),
  (SNat.m 51498150947038664364553241106579456, 3, 3, 3),
  (SNat.p 2649537761979818284112886628352, 10, 0, 0),
  (SNat.p 2252395711937724337862398181376, 9, 1, 0),
  (SNat.p 118403236671350820578530754035712, 8, 2, 0),
  (SNat.p 70945033845951368128560434774016, 8, 1, 1),
  (SNat.p 257697490735666938587863031218176, 7, 3, 0),
  (SNat.p 27036762071533360092794601865216, 7, 2, 1),
  (SNat.p 386349477469253064932694031335424, 6, 4, 0),
  (SNat.p 332176729096981279347430716866560, 6, 3, 1),
  (SNat.p 1645793587099703396925184382337024, 6, 2, 2),
  (SNat.p 330829129836484120437465477545984, 5, 5, 0),
  (SNat.p 1745196133638595863540474954383360, 5, 4, 1),
  (SNat.p 8134961785883129256251899382857728, 5, 3, 2),
  (SNat.p 12665217625897214869218651231223808, 4, 4, 2),
  (SNat.p 16531321977729079507698752329613312, 4, 3, 3),
  (SNat.m 182169065098321070384031465472, 11, 0, 0),
  (SNat.m 206006445939834234109060710400, 10, 1, 0),
  (SNat.m 13493585092456236095575846551552, 9, 2, 0),
  (SNat.m 6984799411288273701380204527616, 9, 1, 1),
  (SNat.m 35441798880100785610915280060416, 8, 3, 0),
  (SNat.m 5737477575630514367769643843584, 8, 2, 1),
  (SNat.m 64276187013142538012471850958848, 7, 4, 0),
  (SNat.p 45542966399023298120105364291584, 7, 3, 1),
  (SNat.m 32911886332687079097579172003840, 7, 2, 2),
  (SNat.m 59320809913222041681890245607424, 6, 5, 0),
  (SNat.m 51305888590651267366716201500672, 6, 4, 1),
  (SNat.m 745011372113310296502534104154112, 6, 3, 2),
  (SNat.m 235323532597683503347129710018560, 5, 5, 1),
  (SNat.m 2320666875679099881939338872750080, 5, 4, 2),
  (SNat.m 3414675014546278749516578422784000, 5, 3, 3),
  (SNat.m 4160319945640314783931259424866304, 4, 4, 3),
  (SNat.p 8269227921950784662536192000, 12, 0, 0),
  (SNat.p 12399424698880068039378731008, 11, 1, 0),
  (SNat.p 1009762508513936082384776593408, 10, 2, 0),
  (SNat.p 422622719293209003835458060288, 10, 1, 1),
  (SNat.p 2978001837354611260506675085312, 9, 3, 0),
  (SNat.p 1206101286484703538575445065728, 9, 2, 1),
  (SNat.p 7146581275831810234323407208448, 8, 4, 0),
  (SNat.m 5541011835069311452814610792448, 8, 3, 1),
  (SNat.m 4227136794436248140439208591360, 8, 2, 2),
  (SNat.p 7712416319447652254262155542528, 7, 5, 0),
  (SNat.m 14692348480314224012479457918976, 7, 4, 1),
  (SNat.p 6365179320529355655663132344320, 7, 3, 2),
  (SNat.p 7677377246616817956549533106176, 6, 6, 0),
  (SNat.p 3389270195045743863355760705536, 6, 5, 1),
  (SNat.p 178667307329083515983131312128000, 6, 4, 2),
  (SNat.p 311754413929262566911227528740864, 6, 3, 3),
  (SNat.p 319339606448813438057663388712960, 5, 5, 2),
  (SNat.p 653465395961550797179394736521216, 5, 4, 3),
  (SNat.p 657686163073796813646600012300288, 4, 4, 4),
  (SNat.m 237148652420822746454294528, 13, 0, 0),
  (SNat.m 393487621020725778195677184, 12, 1, 0),
  (SNat.m 47607798509214373297661149184, 11, 2, 0),
  (SNat.m 15285934473480976996398792704, 11, 1, 1),
  (SNat.m 142086011152146670690492219392, 10, 3, 0),
  (SNat.m 79016175030434715052770590720, 10, 2, 1),
  (SNat.m 451793701798939824903314997248, 9, 4, 0),
  (SNat.p 113443476862248956990796595200, 9, 3, 1),
  (SNat.p 156742919371820862895032369152, 9, 2, 2),
  (SNat.m 656139342444757476621561102336, 8, 5, 0),
  (SNat.p 1282612553768121433934882930688, 8, 4, 1),
  (SNat.p 2120938979925029121770800545792, 8, 3, 2),
  (SNat.m 635861884393011862241485520896, 7, 6, 0),
  (SNat.p 1574412969482441065643275976704, 7, 5, 1),
  (SNat.m 2879778953128761048354223292416, 7, 4, 2),
  (SNat.m 9026965595352176210936231624704, 7, 3, 3),
  (SNat.p 302721321466119933358336114688, 6, 6, 1),
  (SNat.m 18900769728511575332975619866624, 6, 5, 2),
  (SNat.m 49314792413632069463355156332544, 6, 4, 3),
  (SNat.m 62652232237688692758067508412416, 5, 5, 3),
  (SNat.m 74611250187258347613093214814208, 5, 4, 4),
  (SNat.p 3920489449564965632475136, 14, 0, 0),
  (SNat.p 3669234418125482961666048, 13, 1, 0),
  (SNat.p 1278876579977593710606024704, 12, 2, 0),
  (SNat.p 343826580176429996853690368, 12, 1, 1),
  (SNat.p 3533012788281279553076199424, 11, 3, 0),
  (SNat.p 1969211117971675923490013184, 11, 2, 1),
  (SNat.p 14000829993525958040470159360, 10, 4, 0),
  (SNat.p 4502140473124846163629965312, 10, 3, 1),
  (SNat.m 1764189099484128196132077568, 10, 2, 2),
  (SNat.p 28873785196432175899158249472, 9, 5, 0),
  (SNat.m 31530964166753050083828170752, 9, 4, 1),
  (SNat.m 69860516881593910228703772672, 9, 3, 2),
  (SNat.p 31338791657612794585918996480, 8, 6, 0),
  (SNat.m 87954551747482618154595647488, 8, 5, 1),
  (SNat.m 230841952812399649347539566592, 8, 4, 2),
  (SNat.m 73945620524270816863881003008, 8, 3, 3),
  (SNat.p 27784124193216727543445454848, 7, 7, 0),
  (SNat.m 60638977406690537764965842944, 7, 6, 1),
  (SNat.p 414083418027590862625705033728, 7, 5, 2),
  (SNat.p 1316403876596150924993691123712, 7, 4, 3),
  (SNat.p 677834378550959869955714056192, 6, 6, 2),
  (SNat.p 2811322570818674813946325630976, 6, 5, 3),
  (SNat.p 4637897555616562325311253905408, 6, 4, 4),
  (SNat.p 4270642590391189592916627554304, 5, 5, 4),
  (SNat.m 28949889696634761117696, 15, 0, 0),
  (SNat.p 49393553735309038977024, 14, 1, 0),
  (SNat.m 14761266228948155800485888, 13, 2, 0),
  (SNat.m 3918223206971158197960704, 13, 1, 1),
  (SNat.m 35817716501984848285532160, 12, 3, 0),
  (SNat.m 19254468774161310235492352, 12, 2, 1),
  (SNat.m 166066507053615595860787200, 11, 4, 0),
  (SNat.m 121013144404351536217456640, 11, 3, 1),
  (SNat.p 127475481214941790988140544, 11, 2, 2),
  (SNat.m 454074012345588557480460288, 10, 5, 0),
  (SNat.p 135925974522957639557578752, 10, 4, 1),
  (SNat.m 27987078011186782173921280, 10, 3, 2),
  (SNat.m 674894386921024040950824960, 9, 6, 0),
  (SNat.p 864283723753586448152920064, 9, 5, 1),
  (SNat.p 7800952124447370277082365952, 9, 4, 2),
  (SNat.p 2515713817611555003281965056, 9, 3, 3),
  (SNat.m 531770232379620836637671424, 8, 7, 0),
  (SNat.p 2318642212364608334800617472, 8, 6, 1),
  (SNat.m 2407365609195850764684099584, 8, 5, 2),
  (SNat.m 1868880157174309642559291392, 8, 4, 3),
  (SNat.p 107984708360040868061642752, 7, 7, 1),
  (SNat.m 5832139818525326896646848512, 7, 6, 2),
  (SNat.m 35193430830991842712909512704, 7, 5, 3),
  (SNat.m 104528495807031044949388820480, 7, 4, 4),
  (SNat.m 64450935020663088352069681152, 6, 6, 3),
  (SNat.m 102288686815680340660844494848, 6, 5, 4),
  (SNat.m 137740170278986064038811664384, 5, 5, 5)
]

/-- Witness term list for `evalHerm3D` / `evalHerm3DHat` in `CohnElkies.lean` (816 terms). -/
noncomputable def witnessTerms : List (ℝ × Nat × Nat × Nat) :=
  hermOrbitData.flatMap fun (c, k1, k2, k3) =>
    (orbitTriples k1 k2 k3).map fun (a, b, k) =>
      (c.toReal / (SCALE_Q : ℝ), a, b, k)

/-! ### Part 1: Real Polynomial Evaluators `P_herm_scaled`, `Q_herm_scaled`, `P_monom_scaled` -/

def evalOrbitHeven (k1 k2 k3 : Nat) (z0 z1 z2 : ℝ) : ℝ :=
  ((orbitTriples k1 k2 k3).map fun (a, b, k) =>
    evalHEven a (z0 ^ 2) * evalHEven b (z1 ^ 2) * evalHEven k (z2 ^ 2)).sum

def evalOrbitMonom (k1 k2 k3 : Nat) (z0 z1 z2 : ℝ) : ℝ :=
  ((orbitTriples k1 k2 k3).map fun (a, b, k) =>
    (z0 ^ 2) ^ a * (z1 ^ 2) ^ b * (z2 ^ 2) ^ k).sum

noncomputable def evalHermList (signed : Bool) : List (SNat × Nat × Nat × Nat) → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | (c, k1, k2, k3) :: rest, z0, z1, z2 =>
    let sgn : ℝ := if signed && ((k1 + k2 + k3) % 2 == 1) then -1 else 1
    sgn * c.toReal * evalOrbitHeven k1 k2 k3 z0 z1 z2 + evalHermList signed rest z0 z1 z2

noncomputable def evalMonomList : List (SNat × Nat × Nat × Nat) → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | (c, k1, k2, k3) :: rest, z0, z1, z2 =>
    c.toReal * evalOrbitMonom k1 k2 k3 z0 z1 z2 + evalMonomList rest z0 z1 z2

noncomputable def P_herm_scaled (z0 z1 z2 : ℝ) : ℝ := evalHermList false hermOrbitData z0 z1 z2
noncomputable def Q_herm_scaled (w0 w1 w2 : ℝ) : ℝ := evalHermList true hermOrbitData w0 w1 w2
noncomputable def P_monom_scaled (z0 z1 z2 : ℝ) : ℝ := evalMonomList monomOrbitData z0 z1 z2

/-! ### Part 2: Link to `evalHerm3D` and `evalHerm3DHat` -/

lemma evalHEven_mul_exp (k : Nat) (x : ℝ) :
    psiR (2 * k) x = evalHEven k ((Real.sqrt Real.pi * x) ^ 2) * Real.exp (-Real.pi * x ^ 2) := by
  unfold psiR
  rw [evalHEven_eq_hermitePhys]
  have harg : Real.sqrt 2 * (Real.sqrt Real.pi * x) = Real.sqrt (2 * Real.pi) * x := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring
  rw [harg]

lemma evalHerm3D_map_orbit (c : SNat) (k1 k2 k3 : Nat) (x : Fin 3 → ℝ) :
    evalHerm3D ((orbitTriples k1 k2 k3).map fun (a, b, k) => (c.toReal / (SCALE_Q : ℝ), a, b, k)) x =
      (c.toReal * evalOrbitHeven k1 k2 k3 (Real.sqrt Real.pi * x 0) (Real.sqrt Real.pi * x 1)
        (Real.sqrt Real.pi * x 2) / (SCALE_Q : ℝ)) *
      Real.exp (-Real.pi * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) := by
  have hgen : ∀ (l : List (Nat × Nat × Nat)),
      evalHerm3D (l.map fun (a, b, k) => (c.toReal / (SCALE_Q : ℝ), a, b, k)) x =
        (c.toReal * (l.map fun (a, b, k) =>
          evalHEven a ((Real.sqrt Real.pi * x 0) ^ 2) *
          evalHEven b ((Real.sqrt Real.pi * x 1) ^ 2) *
          evalHEven k ((Real.sqrt Real.pi * x 2) ^ 2)).sum / (SCALE_Q : ℝ)) *
        Real.exp (-Real.pi * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) := by
    intro l
    induction l with
    | nil => simp [evalHerm3D]
    | cons t rest ih =>
      rcases t with ⟨a, b, k⟩
      unfold evalHerm3D at ih ⊢
      simp only [List.map_cons, List.sum_cons]
      rw [ih, evalHEven_mul_exp a (x 0), evalHEven_mul_exp b (x 1), evalHEven_mul_exp k (x 2)]

      have hexp : Real.exp (-Real.pi * x 0 ^ 2) * Real.exp (-Real.pi * x 1 ^ 2) *
          Real.exp (-Real.pi * x 2 ^ 2) = Real.exp (-Real.pi * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      linear_combination (c.toReal / (SCALE_Q : ℝ)) *
        (evalHEven a ((Real.sqrt Real.pi * x 0) ^ 2) * evalHEven b ((Real.sqrt Real.pi * x 1) ^ 2) *
          evalHEven k ((Real.sqrt Real.pi * x 2) ^ 2)) * hexp
  exact hgen (orbitTriples k1 k2 k3)

lemma orbitTriples_sum_eq (k1 k2 k3 : Nat) :
    ∀ t ∈ orbitTriples k1 k2 k3, t.1 + t.2.1 + t.2.2 = k1 + k2 + k3 := by
  unfold orbitTriples
  split_ifs with h1 h2 h3
  · intro t ht; simp at ht; subst ht; rfl
  · have h12 : k1 = k2 := Nat.beq_eq.mp h1
    intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> dsimp only <;> omega
  · have h23 : k2 = k3 := Nat.beq_eq.mp h3
    intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> dsimp only <;> omega
  · intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

lemma neg_one_pow_eq_sgn (n : Nat) :
    ((-1 : ℝ) ^ n) = (if n % 2 == 1 then (-1 : ℝ) else 1) := by
  by_cases h : n % 2 = 1
  · have hb : (n % 2 == 1) = true := by simp [h]
    simp only [hb, ↓reduceIte]
    exact Odd.neg_one_pow (Nat.odd_iff.mpr h)
  · have h0 : n % 2 = 0 := by omega
    have hb : (n % 2 == 1) = false := by simp [h0]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    exact Even.neg_one_pow (Nat.even_iff.mpr h0)

lemma evalHerm3DHat_map_orbit (c : SNat) (k1 k2 k3 : Nat) (u : Fin 3 → ℝ) :
    evalHerm3DHat ((orbitTriples k1 k2 k3).map fun (a, b, k) => (c.toReal / (SCALE_Q : ℝ), a, b, k)) u =
      ((if (k1 + k2 + k3) % 2 == 1 then (-1 : ℝ) else 1) * c.toReal *
        evalOrbitHeven k1 k2 k3 (Real.sqrt Real.pi * u 0) (Real.sqrt Real.pi * u 1)
          (Real.sqrt Real.pi * u 2) / (SCALE_Q : ℝ)) *
      Real.exp (-Real.pi * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2)) := by
  have hgen : ∀ (l : List (Nat × Nat × Nat)),
      (∀ t ∈ l, t.1 + t.2.1 + t.2.2 = k1 + k2 + k3) →
      evalHerm3DHat (l.map fun (a, b, k) => (c.toReal / (SCALE_Q : ℝ), a, b, k)) u =
        ((if (k1 + k2 + k3) % 2 == 1 then (-1 : ℝ) else 1) * c.toReal * (l.map fun (a, b, k) =>
          evalHEven a ((Real.sqrt Real.pi * u 0) ^ 2) *
          evalHEven b ((Real.sqrt Real.pi * u 1) ^ 2) *
          evalHEven k ((Real.sqrt Real.pi * u 2) ^ 2)).sum / (SCALE_Q : ℝ)) *
        Real.exp (-Real.pi * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2)) := by
    intro l hl
    induction l with
    | nil => simp [evalHerm3DHat]
    | cons t rest ih =>
      rcases t with ⟨a, b, k⟩
      have habk : a + b + k = k1 + k2 + k3 := hl (a, b, k) (List.mem_cons_self ..)
      unfold evalHerm3DHat at ih ⊢
      simp only [List.map_cons, List.sum_cons]
      rw [ih (fun s hs => hl s (List.mem_cons_of_mem _ hs)), habk, neg_one_pow_eq_sgn,
          evalHEven_mul_exp a (u 0), evalHEven_mul_exp b (u 1), evalHEven_mul_exp k (u 2)]
      have hexp : Real.exp (-Real.pi * u 0 ^ 2) * Real.exp (-Real.pi * u 1 ^ 2) *
          Real.exp (-Real.pi * u 2 ^ 2) = Real.exp (-Real.pi * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      linear_combination ((if (k1 + k2 + k3) % 2 == 1 then (-1 : ℝ) else 1) * c.toReal / (SCALE_Q : ℝ)) *
        (evalHEven a ((Real.sqrt Real.pi * u 0) ^ 2) * evalHEven b ((Real.sqrt Real.pi * u 1) ^ 2) *
          evalHEven k ((Real.sqrt Real.pi * u 2) ^ 2)) * hexp
  exact hgen (orbitTriples k1 k2 k3) (orbitTriples_sum_eq k1 k2 k3)

lemma evalHerm3D_append (l1 l2 : List (ℝ × Nat × Nat × Nat)) (x : Fin 3 → ℝ) :
    evalHerm3D (l1 ++ l2) x = evalHerm3D l1 x + evalHerm3D l2 x := by
  unfold evalHerm3D; simp [List.map_append, List.sum_append]

lemma evalHerm3DHat_append (l1 l2 : List (ℝ × Nat × Nat × Nat)) (u : Fin 3 → ℝ) :
    evalHerm3DHat (l1 ++ l2) u = evalHerm3DHat l1 u + evalHerm3DHat l2 u := by
  unfold evalHerm3DHat; simp [List.map_append, List.sum_append]

theorem evalHerm3D_witness_eq (x : Fin 3 → ℝ) :
    evalHerm3D witnessTerms x =
      (P_herm_scaled (Real.sqrt Real.pi * x 0) (Real.sqrt Real.pi * x 1) (Real.sqrt Real.pi * x 2) / (SCALE_Q : ℝ)) *
      Real.exp (-Real.pi * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) := by
  have hgen : ∀ (l : List (SNat × Nat × Nat × Nat)),
      evalHerm3D (l.flatMap fun (c, k1, k2, k3) =>
          (orbitTriples k1 k2 k3).map fun (a, b, k) => (c.toReal / (SCALE_Q : ℝ), a, b, k)) x =
        (evalHermList false l (Real.sqrt Real.pi * x 0) (Real.sqrt Real.pi * x 1) (Real.sqrt Real.pi * x 2) / (SCALE_Q : ℝ)) *
        Real.exp (-Real.pi * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) := by
    intro l
    induction l with
    | nil => simp [evalHerm3D, evalHermList]
    | cons t rest ih =>
      rcases t with ⟨c, k1, k2, k3⟩
      simp only [List.flatMap_cons, evalHerm3D_append, evalHermList, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, one_mul]
      rw [evalHerm3D_map_orbit, ih]
      ring
  exact hgen hermOrbitData

theorem evalHerm3DHat_witness_eq (u : Fin 3 → ℝ) :
    evalHerm3DHat witnessTerms u =
      (Q_herm_scaled (Real.sqrt Real.pi * u 0) (Real.sqrt Real.pi * u 1) (Real.sqrt Real.pi * u 2) / (SCALE_Q : ℝ)) *
      Real.exp (-Real.pi * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2)) := by
  have hgen : ∀ (l : List (SNat × Nat × Nat × Nat)),
      evalHerm3DHat (l.flatMap fun (c, k1, k2, k3) =>
          (orbitTriples k1 k2 k3).map fun (a, b, k) => (c.toReal / (SCALE_Q : ℝ), a, b, k)) u =
        (evalHermList true l (Real.sqrt Real.pi * u 0) (Real.sqrt Real.pi * u 1) (Real.sqrt Real.pi * u 2) / (SCALE_Q : ℝ)) *
        Real.exp (-Real.pi * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2)) := by
    intro l
    induction l with
    | nil => simp [evalHerm3DHat, evalHermList]
    | cons t rest ih =>
      rcases t with ⟨c, k1, k2, k3⟩
      simp only [List.flatMap_cons, evalHerm3DHat_append, evalHermList, Bool.true_and]
      rw [evalHerm3DHat_map_orbit, ih]
      ring
  exact hgen hermOrbitData

/-! ### Part 3: `S₃`-Symmetry & `IsEvenPoly3 15` & `IsEvenIntPolyL1 15` -/

lemma evalOrbitHeven_swap01 (k1 k2 k3 : Nat) (x y z : ℝ) :
    evalOrbitHeven k1 k2 k3 y x z = evalOrbitHeven k1 k2 k3 x y z := by
  unfold evalOrbitHeven orbitTriples
  split_ifs with h1 h2 h3
  · have := Nat.beq_eq.mp h1; subst this; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  · simp; ring
  · simp; ring
  · simp; ring

lemma evalOrbitHeven_swap12 (k1 k2 k3 : Nat) (x y z : ℝ) :
    evalOrbitHeven k1 k2 k3 x z y = evalOrbitHeven k1 k2 k3 x y z := by
  unfold evalOrbitHeven orbitTriples
  split_ifs with h1 h2 h3
  · have := Nat.beq_eq.mp h2; subst this; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  · simp; ring
  · simp; ring
  · simp; ring

lemma evalOrbitMonom_swap01 (k1 k2 k3 : Nat) (x y z : ℝ) :
    evalOrbitMonom k1 k2 k3 y x z = evalOrbitMonom k1 k2 k3 x y z := by
  unfold evalOrbitMonom orbitTriples
  split_ifs with h1 h2 h3
  · have := Nat.beq_eq.mp h1; subst this; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  · simp; ring
  · simp; ring
  · simp; ring

lemma evalOrbitMonom_swap12 (k1 k2 k3 : Nat) (x y z : ℝ) :
    evalOrbitMonom k1 k2 k3 x z y = evalOrbitMonom k1 k2 k3 x y z := by
  unfold evalOrbitMonom orbitTriples
  split_ifs with h1 h2 h3
  · have := Nat.beq_eq.mp h2; subst this; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  · simp; ring
  · simp; ring
  · simp; ring

lemma evalOrbitMonom_abs (k1 k2 k3 : Nat) (x y z : ℝ) :
    evalOrbitMonom k1 k2 k3 |x| |y| |z| = evalOrbitMonom k1 k2 k3 x y z := by
  unfold evalOrbitMonom
  simp only [sq_abs]

lemma evalHermList_swap01 (signed : Bool) : ∀ l x y z,
    evalHermList signed l y x z = evalHermList signed l x y z
  | [], _, _, _ => rfl
  | (_, k1, k2, k3) :: rest, x, y, z => by
    simp only [evalHermList, evalOrbitHeven_swap01, evalHermList_swap01 signed rest]

lemma evalHermList_swap12 (signed : Bool) : ∀ l x y z,
    evalHermList signed l x z y = evalHermList signed l x y z
  | [], _, _, _ => rfl
  | (_, k1, k2, k3) :: rest, x, y, z => by
    simp only [evalHermList, evalOrbitHeven_swap12, evalHermList_swap12 signed rest]

lemma evalMonomList_swap01 : ∀ l x y z, evalMonomList l y x z = evalMonomList l x y z
  | [], _, _, _ => rfl
  | (_, k1, k2, k3) :: rest, x, y, z => by
    simp only [evalMonomList, evalOrbitMonom_swap01, evalMonomList_swap01 rest]

lemma evalMonomList_swap12 : ∀ l x y z, evalMonomList l x z y = evalMonomList l x y z
  | [], _, _, _ => rfl
  | (_, k1, k2, k3) :: rest, x, y, z => by
    simp only [evalMonomList, evalOrbitMonom_swap12, evalMonomList_swap12 rest]

lemma evalMonomList_abs : ∀ l x y z, evalMonomList l |x| |y| |z| = evalMonomList l x y z
  | [], _, _, _ => rfl
  | (_, k1, k2, k3) :: rest, x, y, z => by
    simp only [evalMonomList, evalOrbitMonom_abs, evalMonomList_abs rest]

theorem Q_herm_scaled_swap01 (x y z : ℝ) : Q_herm_scaled y x z = Q_herm_scaled x y z :=
  evalHermList_swap01 true hermOrbitData x y z
theorem Q_herm_scaled_swap12 (x y z : ℝ) : Q_herm_scaled x z y = Q_herm_scaled x y z :=
  evalHermList_swap12 true hermOrbitData x y z
theorem P_herm_scaled_swap01 (x y z : ℝ) : P_herm_scaled y x z = P_herm_scaled x y z :=
  evalHermList_swap01 false hermOrbitData x y z
theorem P_herm_scaled_swap12 (x y z : ℝ) : P_herm_scaled x z y = P_herm_scaled x y z :=
  evalHermList_swap12 false hermOrbitData x y z
theorem P_monom_scaled_swap01 (x y z : ℝ) : P_monom_scaled y x z = P_monom_scaled x y z :=
  evalMonomList_swap01 monomOrbitData x y z
theorem P_monom_scaled_swap12 (x y z : ℝ) : P_monom_scaled x z y = P_monom_scaled x y z :=
  evalMonomList_swap12 monomOrbitData x y z
theorem P_monom_scaled_abs (x y z : ℝ) : P_monom_scaled |x| |y| |z| = P_monom_scaled x y z :=
  evalMonomList_abs monomOrbitData x y z

/-- Degree check `k1 + k2 + k3 ≤ 15` on orbit lists. -/
def checkOrbitDeg15 (l : List (SNat × Nat × Nat × Nat)) : Bool :=
  l.all fun (_, k1, k2, k3) => Nat.ble (Nat.add (Nat.add k1 k2) k3) 15

set_option maxRecDepth 2048 in
private theorem hermOrbit_deg15 : checkOrbitDeg15 hermOrbitData = true := rfl
set_option maxRecDepth 2048 in
private theorem monomOrbit_deg15 : checkOrbitDeg15 monomOrbitData = true := rfl

lemma evalOrbitHeven_evenPoly3 (k1 k2 k3 : Nat) (hd : k1 + k2 + k3 ≤ 15) :
    IsEvenPoly3 15 (evalOrbitHeven k1 k2 k3) := by
  have hgen : ∀ (l : List (Nat × Nat × Nat)),
      (∀ t ∈ l, t.1 + t.2.1 + t.2.2 ≤ 15) →
      IsEvenPoly3 15 (fun x y z => (l.map fun (a, b, k) =>
        evalHEven a (x ^ 2) * evalHEven b (y ^ 2) * evalHEven k (z ^ 2)).sum) := by
    intro l hl
    induction l with
    | nil => simpa using IsEvenPoly3.zero 15
    | cons t rest ih =>
      rcases t with ⟨a, b, k⟩
      have habk := hl (a, b, k) (List.mem_cons_self ..); dsimp only at habk
      have h1 : IsEvenPoly3 15 (fun x y z => evalHEven a (x ^ 2) * evalHEven b (y ^ 2) * evalHEven k (z ^ 2)) :=
        IsEvenPoly3.sep habk ⟨evalHEven a, evalHEven_L1 a, fun _ => rfl⟩
          ⟨evalHEven b, evalHEven_L1 b, fun _ => rfl⟩
          ⟨evalHEven k, evalHEven_L1 k, fun _ => rfl⟩
      have h2 := ih (fun s hs => hl s (List.mem_cons_of_mem _ hs))
      simpa [List.map_cons, List.sum_cons] using h1.add h2
  exact hgen (orbitTriples k1 k2 k3) (fun t ht => by rw [orbitTriples_sum_eq k1 k2 k3 t ht]; exact hd)

lemma evalOrbitMonom_evenPoly3 (k1 k2 k3 : Nat) (hd : k1 + k2 + k3 ≤ 15) :
    IsEvenPoly3 15 (evalOrbitMonom k1 k2 k3) := by
  have hpowL1 : ∀ a : Nat, IsEvenIntPolyL1 a 1 (fun x => (x ^ 2) ^ a) := by
    intro a
    refine ⟨fun t => t ^ a, ⟨fun i => if i = a then 1 else 0, ?_, ?_⟩, fun _ => rfl⟩
    · rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hne; simp [hne]
      · intro hnm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self a)) hnm
    · intro t
      rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hne; simp [hne]
      · intro hnm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self a)) hnm
  have hgen : ∀ (l : List (Nat × Nat × Nat)),
      (∀ t ∈ l, t.1 + t.2.1 + t.2.2 ≤ 15) →
      IsEvenPoly3 15 (fun x y z => (l.map fun (a, b, k) => (x ^ 2) ^ a * (y ^ 2) ^ b * (z ^ 2) ^ k).sum) := by
    intro l hl
    induction l with
    | nil => simpa using IsEvenPoly3.zero 15
    | cons t rest ih =>
      rcases t with ⟨a, b, k⟩
      have habk := hl (a, b, k) (List.mem_cons_self ..); dsimp only at habk
      have h1 : IsEvenPoly3 15 (fun x y z => (x ^ 2) ^ a * (y ^ 2) ^ b * (z ^ 2) ^ k) :=
        IsEvenPoly3.sep habk (hpowL1 a) (hpowL1 b) (hpowL1 k)
      have h2 := ih (fun s hs => hl s (List.mem_cons_of_mem _ hs))
      simpa [List.map_cons, List.sum_cons] using h1.add h2
  exact hgen (orbitTriples k1 k2 k3) (fun t ht => by rw [orbitTriples_sum_eq k1 k2 k3 t ht]; exact hd)

theorem Q_herm_scaled_evenPoly3 : IsEvenPoly3 15 Q_herm_scaled := by
  have hgen : ∀ l, checkOrbitDeg15 l = true → IsEvenPoly3 15 (evalHermList true l) := by
    intro l hl
    induction l with
    | nil => simpa [evalHermList] using IsEvenPoly3.zero 15
    | cons t rest ih =>
      rcases t with ⟨c, k1, k2, k3⟩
      simp only [checkOrbitDeg15, List.all_cons, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at hl
      have h1 := (evalOrbitHeven_evenPoly3 k1 k2 k3 hl.1).smul
        ((if (k1 + k2 + k3) % 2 == 1 then (-1 : ℝ) else 1) * c.toReal)
      have h2 := ih hl.2
      simpa [evalHermList, Bool.true_and, mul_assoc] using h1.add h2
  exact hgen hermOrbitData hermOrbit_deg15

theorem P_herm_scaled_evenPoly3 : IsEvenPoly3 15 P_herm_scaled := by
  have hgen : ∀ l, checkOrbitDeg15 l = true → IsEvenPoly3 15 (evalHermList false l) := by
    intro l hl
    induction l with
    | nil => simpa [evalHermList] using IsEvenPoly3.zero 15
    | cons t rest ih =>
      rcases t with ⟨c, k1, k2, k3⟩
      simp only [checkOrbitDeg15, List.all_cons, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at hl
      have h1 := (evalOrbitHeven_evenPoly3 k1 k2 k3 hl.1).smul c.toReal
      have h2 := ih hl.2
      simpa [evalHermList, Bool.false_and] using h1.add h2
  exact hgen hermOrbitData hermOrbit_deg15

theorem P_monom_scaled_evenPoly3 : IsEvenPoly3 15 P_monom_scaled := by
  have hgen : ∀ l, checkOrbitDeg15 l = true → IsEvenPoly3 15 (evalMonomList l) := by
    intro l hl
    induction l with
    | nil => simpa [evalMonomList] using IsEvenPoly3.zero 15
    | cons t rest ih =>
      rcases t with ⟨c, k1, k2, k3⟩
      simp only [checkOrbitDeg15, List.all_cons, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at hl
      have h1 := (evalOrbitMonom_evenPoly3 k1 k2 k3 hl.1).smul c.toReal
      have h2 := ih hl.2
      simpa [evalMonomList] using h1.add h2
  exact hgen monomOrbitData monomOrbit_deg15

/-- Exact `L¹` bound for `Q_herm_scaled (·) b c` and `P_herm_scaled (·) b c` when `b, c ≤ 7`. -/
def He49Bound (k : Nat) : Nat := L1He k * 49 ^ k

def orbitHeL1 (k1 k2 k3 : Nat) : Nat :=
  ((orbitTriples k1 k2 k3).map fun (a, b, k) => L1He a * He49Bound b * He49Bound k).sum

def hermListL1 : List (SNat × Nat × Nat × Nat) → Nat
  | [] => 0
  | (c, k1, k2, k3) :: rest => snatAbs c * orbitHeL1 k1 k2 k3 + hermListL1 rest

def Q_L1_BOUND : Nat := 694777958842478868800638328418956258354751541369634350399094784

set_option maxRecDepth 2048 in
private theorem hermListL1_le : Nat.ble (hermListL1 hermOrbitData) Q_L1_BOUND = true := rfl

lemma evalOrbitHeven_evenL1 (k1 k2 k3 b c : Nat) (hd : k1 + k2 + k3 ≤ 15) (hb : b ≤ 7) (hc : c ≤ 7) :
    IsEvenIntPolyL1 15 (orbitHeL1 k1 k2 k3) (fun w0 => evalOrbitHeven k1 k2 k3 w0 (b : ℝ) (c : ℝ)) := by
  have hgen : ∀ (l : List (Nat × Nat × Nat)),
      (∀ t ∈ l, t.1 + t.2.1 + t.2.2 ≤ 15) →
      IsEvenIntPolyL1 15 ((l.map fun (a, i, j) => L1He a * He49Bound i * He49Bound j).sum)
        (fun w0 => (l.map fun (a, i, j) =>
          evalHEven a (w0 ^ 2) * evalHEven i ((b : ℝ) ^ 2) * evalHEven j ((c : ℝ) ^ 2)).sum) := by
    intro l hl
    induction l with
    | nil =>
      have h0 := (IsIntPolyL1.const 0).mono (D2 := 15) (M2 := 0) (Nat.zero_le 15) (Nat.zero_le 0)
      exact ⟨fun _ => 0, by simpa using h0, fun _ => by simp⟩
    | cons t rest ih =>
      rcases t with ⟨a, i, j⟩
      have haij := hl (a, i, j) (List.mem_cons_self ..); dsimp only at haij
      rcases (evalHEven_L1 i).eval_int_abs_le (b * b) with ⟨zb, hzbeq, hzbbd⟩
      rcases (evalHEven_L1 j).eval_int_abs_le (c * c) with ⟨zc, hzceq, hzcbd⟩
      have hbm : max (b * b) 1 ≤ 49 := max_le (by nlinarith) (by omega)
      have hcm : max (c * c) 1 ≤ 49 := max_le (by nlinarith) (by omega)
      have hzb49 : zb.natAbs ≤ He49Bound i := le_trans hzbbd (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbm _))
      have hzc49 : zc.natAbs ≤ He49Bound j := le_trans hzcbd (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcm _))
      have h1 : IsEvenIntPolyL1 15 (L1He a * He49Bound i * He49Bound j)
          (fun w0 => evalHEven a (w0 ^ 2) * evalHEven i ((b : ℝ) ^ 2) * evalHEven j ((c : ℝ) ^ 2)) := by
        have hm := ((evalHEven_L1 a).smul (zb * zc)).mono (D2 := 15) (M2 := L1He a * He49Bound i * He49Bound j) (by omega) (by
          rw [Int.natAbs_mul]
          calc zb.natAbs * zc.natAbs * L1He a
              = L1He a * zb.natAbs * zc.natAbs := by ring
            _ ≤ L1He a * He49Bound i * He49Bound j :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hzb49) hzc49)
        refine ⟨_, hm, fun w0 => ?_⟩
        dsimp only
        have hsqb : ((b * b : Nat) : ℝ) = (b : ℝ) ^ 2 := by push_cast; ring
        have hsqc : ((c * c : Nat) : ℝ) = (c : ℝ) ^ 2 := by push_cast; ring
        rw [← hsqb, ← hsqc, hzbeq, hzceq]; push_cast; ring
      have h2 := ih (fun s hs => hl s (List.mem_cons_of_mem _ hs))
      simpa [List.map_cons, List.sum_cons] using h1.add h2
  exact hgen (orbitTriples k1 k2 k3) (fun t ht => by rw [orbitTriples_sum_eq k1 k2 k3 t ht]; exact hd)

theorem evalHermList_evenL1 (signed : Bool) (b c : Nat) (hb : b ≤ 7) (hc : c ≤ 7) :
    IsEvenIntPolyL1 15 Q_L1_BOUND (fun w0 => evalHermList signed hermOrbitData w0 (b : ℝ) (c : ℝ)) := by
  have hgen : ∀ l, checkOrbitDeg15 l = true →
      IsEvenIntPolyL1 15 (hermListL1 l) (fun w0 => evalHermList signed l w0 (b : ℝ) (c : ℝ)) := by
    intro l hl
    induction l with
    | nil =>
      have h0 := (IsIntPolyL1.const 0).mono (D2 := 15) (M2 := 0) (Nat.zero_le 15) (Nat.zero_le 0)
      exact ⟨fun _ => 0, by simpa [hermListL1] using h0, fun _ => by simp [evalHermList]⟩
    | cons t rest ih =>
      rcases t with ⟨co, k1, k2, k3⟩
      simp only [checkOrbitDeg15, List.all_cons, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at hl
      let sZ : ℤ := if signed && ((k1 + k2 + k3) % 2 == 1) then -1 else 1
      have hsabs : (sZ * co.toInt).natAbs = snatAbs co := by
        rw [Int.natAbs_mul, ← snatAbs_eq_toInt_natAbs]
        dsimp only [sZ]; split_ifs <;> simp
      have h1 := ((evalOrbitHeven_evenL1 k1 k2 k3 b c hl.1 hb hc).smul (sZ * co.toInt)).mono
        (le_refl 15) (by rw [hsabs])
      have h1' : IsEvenIntPolyL1 15 (snatAbs co * orbitHeL1 k1 k2 k3)
          (fun w0 => (if signed && ((k1 + k2 + k3) % 2 == 1) then (-1 : ℝ) else 1) * co.toReal *
            evalOrbitHeven k1 k2 k3 w0 (b : ℝ) (c : ℝ)) := by
        rcases h1 with ⟨g, hg, hgeq⟩
        refine ⟨g, hg, fun w0 => ?_⟩
        rw [← hgeq w0, SNat.toReal_eq_intCast]
        dsimp only [sZ]; split_ifs <;> simp
      have h2 := ih hl.2
      simpa [evalHermList, hermListL1] using h1'.add h2
  exact (hgen hermOrbitData hermOrbit_deg15).mono (le_refl 15) (Nat.ble_eq.mp hermListL1_le)

def orbitMonomL1 (k1 k2 k3 : Nat) : Nat :=
  ((orbitTriples k1 k2 k3).map fun (_, i, j) => 49 ^ i * 49 ^ j).sum

def monomListL1 : List (SNat × Nat × Nat × Nat) → Nat
  | [] => 0
  | (c, k1, k2, k3) :: rest => snatAbs c * orbitMonomL1 k1 k2 k3 + monomListL1 rest

def PM_L1_BOUND : Nat := 225918405135651549003905336437277450359160400783605760

set_option maxRecDepth 2048 in
private theorem monomListL1_le : Nat.ble (monomListL1 monomOrbitData) PM_L1_BOUND = true := rfl

theorem P_monom_scaled_evenL1 (b c : Nat) (hb : b ≤ 7) (hc : c ≤ 7) :
    IsEvenIntPolyL1 15 PM_L1_BOUND (fun w0 => P_monom_scaled w0 (b : ℝ) (c : ℝ)) := by
  have hpow : ∀ (a i j : Nat), a ≤ 15 →
      IsEvenIntPolyL1 15 (49 ^ i * 49 ^ j) (fun w0 => (w0 ^ 2) ^ a * ((b : ℝ) ^ 2) ^ i * ((c : ℝ) ^ 2) ^ j) := by
    intro a i j ha
    let coef : ℤ := ((b * b) ^ i * (c * c) ^ j : Nat)
    have hcb : coef.natAbs ≤ 49 ^ i * 49 ^ j := by
      rw [Int.natAbs_natCast]
      have hb2 : b * b ≤ 49 := by nlinarith
      have hc2 : c * c ≤ 49 := by nlinarith
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hb2 i) (Nat.pow_le_pow_left hc2 j)
    refine ⟨fun t => (coef : ℝ) * t ^ a, ?_, fun w0 => ?_⟩
    · refine ⟨fun m => if m = a then coef else 0, ?_, fun t => ?_⟩
      · rw [Finset.sum_eq_single a]
        · simpa using hcb
        · intro m _ hne; simp [hne]
        · intro hnm; exact absurd (Finset.mem_range.mpr (by omega)) hnm
      · rw [Finset.sum_eq_single a]
        · simp
        · intro m _ hne; simp [hne]
        · intro hnm; exact absurd (Finset.mem_range.mpr (by omega)) hnm
    · dsimp only [coef]
      push_cast; ring
  have horb : ∀ (k1 k2 k3 : Nat), k1 + k2 + k3 ≤ 15 →
      IsEvenIntPolyL1 15 (orbitMonomL1 k1 k2 k3) (fun w0 => evalOrbitMonom k1 k2 k3 w0 (b : ℝ) (c : ℝ)) := by
    intro k1 k2 k3 hd
    have hgen : ∀ l : List (Nat × Nat × Nat), (∀ t ∈ l, t.1 + t.2.1 + t.2.2 ≤ 15) →
        IsEvenIntPolyL1 15 ((l.map fun (_, i, j) => 49 ^ i * 49 ^ j).sum)
          (fun w0 => (l.map fun (a, i, j) => (w0 ^ 2) ^ a * ((b : ℝ) ^ 2) ^ i * ((c : ℝ) ^ 2) ^ j).sum) := by
      intro l hl
      induction l with
      | nil =>
        have h0 := (IsIntPolyL1.const 0).mono (D2 := 15) (M2 := 0) (Nat.zero_le 15) (Nat.zero_le 0)
        exact ⟨fun _ => 0, by simpa using h0, fun _ => by simp⟩
      | cons t rest ih =>
        rcases t with ⟨a, i, j⟩
        have haij := hl (a, i, j) (List.mem_cons_self ..); dsimp only at haij
        have h1 := hpow a i j (by omega)
        have h2 := ih (fun s hs => hl s (List.mem_cons_of_mem _ hs))
        simpa [List.map_cons, List.sum_cons] using h1.add h2
    exact hgen (orbitTriples k1 k2 k3) (fun t ht => by rw [orbitTriples_sum_eq k1 k2 k3 t ht]; exact hd)
  have hgen : ∀ l, checkOrbitDeg15 l = true →
      IsEvenIntPolyL1 15 (monomListL1 l) (fun w0 => evalMonomList l w0 (b : ℝ) (c : ℝ)) := by
    intro l hl
    induction l with
    | nil =>
      have h0 := (IsIntPolyL1.const 0).mono (D2 := 15) (M2 := 0) (Nat.zero_le 15) (Nat.zero_le 0)
      exact ⟨fun _ => 0, by simpa [monomListL1] using h0, fun _ => by simp [evalMonomList]⟩
    | cons t rest ih =>
      rcases t with ⟨co, k1, k2, k3⟩
      simp only [checkOrbitDeg15, List.all_cons, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at hl
      have h1 := ((horb k1 k2 k3 hl.1).smul co.toInt).mono (le_refl 15) (by rw [← snatAbs_eq_toInt_natAbs])
      have h1' : IsEvenIntPolyL1 15 (snatAbs co * orbitMonomL1 k1 k2 k3)
          (fun w0 => co.toReal * evalOrbitMonom k1 k2 k3 w0 (b : ℝ) (c : ℝ)) := by
        rcases h1 with ⟨g, hg, hgeq⟩
        exact ⟨g, hg, fun w0 => by rw [← hgeq w0, SNat.toReal_eq_intCast]⟩
      have h2 := ih hl.2
      simpa [evalMonomList, monomListL1] using h1'.add h2
  exact (hgen monomOrbitData monomOrbit_deg15).mono (le_refl 15) (Nat.ble_eq.mp monomListL1_le)

/-! ### Part 4: Pure `SNat` Evaluators for `Q_herm_scaled`, `P_herm_scaled`, `P_monom_scaled` -/

/-- Build `[evalHEven 0 (x^2), ..., evalHEven 15 (x^2)]` in pure `SNat`. -/
def hevenTableGo (t8 : Nat) : Nat → Nat → SNat → SNat → List SNat
  | 0, _, _, _ => []
  | rem + 1, j, hPrev2, hPrev1 =>
    -- evalHEven (j+1) t = (8*t - (8*j + 2)) * hPrev1 - 8*j*(2*j - 1) * hPrev2
    let lin := snatSub t8 (Nat.add (Nat.mul 8 j) 2)
    let c2 := Nat.mul (Nat.mul 8 j) (Nat.sub (Nat.mul 2 j) 1)
    let nxt := snatAdd (snatMul lin hPrev1) (snatNeg (snatScaleN c2 hPrev2))
    nxt :: hevenTableGo t8 rem (Nat.add j 1) hPrev1 nxt

def hevenTable16 (x : Nat) : List SNat :=
  let t8 := Nat.mul 8 (Nat.mul x x)
  let h0 := SNat.p 1
  let h1 := snatSub t8 2
  h0 :: h1 :: hevenTableGo t8 14 1 h0 h1

/-- Build `[1, x^2, (x^2)^2, ..., (x^2)^15]` in pure `SNat`. -/
def sqPowTableGo (x2 : Nat) : Nat → Nat → List SNat
  | 0, _ => []
  | rem + 1, cur => SNat.p cur :: sqPowTableGo x2 rem (Nat.mul cur x2)

def sqPowTable16 (x : Nat) : List SNat :=
  sqPowTableGo (Nat.mul x x) 16 1

def evalOrbitInt (t0 t1 t2 : List SNat) : List (Nat × Nat × Nat) → SNat → SNat
  | [], acc => acc
  | (a, b, k) :: rest, acc =>
    let va := t0.getD a (SNat.p 0)
    let vb := t1.getD b (SNat.p 0)
    let vk := t2.getD k (SNat.p 0)
    evalOrbitInt t0 t1 t2 rest (snatAdd acc (snatMul (snatMul va vb) vk))

def evalHermListInt (signed : Bool) (t0 t1 t2 : List SNat) :
    List (SNat × Nat × Nat × Nat) → SNat → SNat
  | [], acc => acc
  | (c, k1, k2, k3) :: rest, acc =>
    let orb := evalOrbitInt t0 t1 t2 (orbitTriples k1 k2 k3) (SNat.p 0)
    let term := snatMul c orb
    let term' := if signed && ((k1 + k2 + k3) % 2 == 1) then snatNeg term else term
    evalHermListInt signed t0 t1 t2 rest (snatAdd acc term')

noncomputable def evalQHInt (x0 x1 x2 : Nat) : SNat :=
  evalHermListInt true (hevenTable16 x0) (hevenTable16 x1) (hevenTable16 x2) hermOrbitData (SNat.p 0)

noncomputable def evalPHInt (x0 x1 x2 : Nat) : SNat :=
  evalHermListInt false (hevenTable16 x0) (hevenTable16 x1) (hevenTable16 x2) hermOrbitData (SNat.p 0)

noncomputable def evalPMInt (x0 x1 x2 : Nat) : SNat :=
  evalHermListInt false (sqPowTable16 x0) (sqPowTable16 x1) (sqPowTable16 x2) monomOrbitData (SNat.p 0)

lemma hevenTableGo_spec (x : Nat) : ∀ (rem j : Nat) (hPrev2 hPrev1 : SNat),
    hPrev2.toReal = evalHEven (j - 1) ((x : ℝ) ^ 2) →
    hPrev1.toReal = evalHEven j ((x : ℝ) ^ 2) →
    1 ≤ j →
    ∀ m < rem,
      ((hevenTableGo (Nat.mul 8 (Nat.mul x x)) rem j hPrev2 hPrev1).getD m (SNat.p 0)).toReal =
        evalHEven (j + 1 + m) ((x : ℝ) ^ 2)
  | 0, _, _, _, _, _, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | rem + 1, j, hPrev2, hPrev1, hp2, hp1, hj, m, hm => by
    let t8 := Nat.mul 8 (Nat.mul x x)
    let lin := snatSub t8 (Nat.add (Nat.mul 8 j) 2)
    let c2 := Nat.mul (Nat.mul 8 j) (Nat.sub (Nat.mul 2 j) 1)
    let nxt := snatAdd (snatMul lin hPrev1) (snatNeg (snatScaleN c2 hPrev2))
    have hnxt : nxt.toReal = evalHEven (j + 1) ((x : ℝ) ^ 2) := by
      have hj1 : j + 1 = (j - 1) + 2 := by omega
      have hjm : (j - 1) + 1 = j := by omega
      rw [hj1]
      simp only [nxt, lin, c2, t8, snatAdd_toReal, snatMul_toReal, snatSub_toReal, snatNeg_toReal,
        snatScaleN_toReal, hp1, hp2, Nat.mul_eq, Nat.add_eq, Nat.sub_eq, evalHEven, hjm]
      have hcast_c2 : ((8 * j * (2 * j - 1) : Nat) : ℝ) = ((8 * j * (2 * j - 1) : Nat) : ℝ) := rfl
      have hcast_lin : ((8 * (x * x) : Nat) : ℝ) = 8 * (x : ℝ) ^ 2 := by push_cast; ring
      rw [hcast_lin]; ring
    cases m with
    | zero => dsimp only [hevenTableGo, List.getD_cons_zero]; exact hnxt
    | succ m' =>
      dsimp only [hevenTableGo, List.getD_cons_succ]
      have h := hevenTableGo_spec x rem (Nat.add j 1) hPrev1 nxt
        (by simpa [Nat.add_eq] using hp1) (by simpa [Nat.add_eq] using hnxt) (by simp [Nat.add_eq]) m' (by omega)
      have heq : Nat.add j 1 + 1 + m' = j + 1 + (m' + 1) := by simp [Nat.add_eq]; omega
      rw [heq] at h
      exact h

lemma hevenTable16_getD (x k : Nat) (hk : k ≤ 15) :
    ((hevenTable16 x).getD k (SNat.p 0)).toReal = evalHEven k ((x : ℝ) ^ 2) := by
  rcases k with _ | _ | k'
  · simp [hevenTable16, SNat.toReal, evalHEven]
  · simp only [hevenTable16, List.getD_cons_succ, List.getD_cons_zero, snatSub_toReal, evalHEven, Nat.mul_eq]
    push_cast; ring
  · simp only [hevenTable16, List.getD_cons_succ]
    have h := hevenTableGo_spec x 14 1 (SNat.p 1) (snatSub (Nat.mul 8 (Nat.mul x x)) 2)
      (by simp [SNat.toReal, evalHEven])
      (by simp only [snatSub_toReal, evalHEven, Nat.mul_eq]; push_cast; ring) (le_refl 1) k' (by omega)
    have heq : 1 + 1 + k' = k' + 2 := by omega
    rw [heq] at h; exact h

lemma sqPowTableGo_spec (x : Nat) : ∀ (rem cur m : Nat), m < rem →
    ((sqPowTableGo (Nat.mul x x) rem cur).getD m (SNat.p 0)).toReal = (cur : ℝ) * ((x : ℝ) ^ 2) ^ m
  | 0, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | rem + 1, cur, 0, _ => by simp [sqPowTableGo, SNat.toReal]
  | rem + 1, cur, m + 1, hm => by
    simp only [sqPowTableGo, List.getD_cons_succ]
    rw [sqPowTableGo_spec x rem (Nat.mul cur (Nat.mul x x)) m (by omega)]
    simp only [Nat.mul_eq, Nat.cast_mul, pow_succ']; ring

lemma sqPowTable16_getD (x k : Nat) (hk : k ≤ 15) :
    ((sqPowTable16 x).getD k (SNat.p 0)).toReal = ((x : ℝ) ^ 2) ^ k := by
  unfold sqPowTable16
  rw [sqPowTableGo_spec x 16 1 k (by omega)]
  simp

lemma evalOrbitInt_toReal (t0 t1 t2 : List SNat) (f0 f1 f2 : Nat → ℝ)
    (h0 : ∀ a ≤ 15, (t0.getD a (SNat.p 0)).toReal = f0 a)
    (h1 : ∀ b ≤ 15, (t1.getD b (SNat.p 0)).toReal = f1 b)
    (h2 : ∀ k ≤ 15, (t2.getD k (SNat.p 0)).toReal = f2 k) :
    ∀ (l : List (Nat × Nat × Nat)) (acc : SNat),
    (∀ s ∈ l, s.1 ≤ 15 ∧ s.2.1 ≤ 15 ∧ s.2.2 ≤ 15) →
    (evalOrbitInt t0 t1 t2 l acc).toReal =
      acc.toReal + (l.map fun (a, b, k) => f0 a * f1 b * f2 k).sum
  | [], acc, _ => by simp [evalOrbitInt]
  | (a, b, k) :: rest, acc, hbd => by
    have hh := hbd (a, b, k) (List.mem_cons_self ..); dsimp only at hh
    simp only [evalOrbitInt, List.map_cons, List.sum_cons]
    rw [evalOrbitInt_toReal t0 t1 t2 f0 f1 f2 h0 h1 h2 rest _ (fun s hs => hbd s (List.mem_cons_of_mem _ hs))]
    rw [snatAdd_toReal, snatMul_toReal, snatMul_toReal, h0 a hh.1, h1 b hh.2.1, h2 k hh.2.2]
    ring

theorem evalQHInt_toReal (x0 x1 x2 : Nat) :
    (evalQHInt x0 x1 x2).toReal = Q_herm_scaled (x0 : ℝ) (x1 : ℝ) (x2 : ℝ) := by
  have hgen : ∀ l acc, checkOrbitDeg15 l = true →
      (evalHermListInt true (hevenTable16 x0) (hevenTable16 x1) (hevenTable16 x2) l acc).toReal =
        acc.toReal + evalHermList true l (x0 : ℝ) (x1 : ℝ) (x2 : ℝ) := by
    intro l
    induction l with
    | nil => intro acc _; simp [evalHermListInt, evalHermList]
    | cons t rest ih =>
      intro acc hl
      rcases t with ⟨c, k1, k2, k3⟩
      simp only [checkOrbitDeg15, List.all_cons, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at hl
      have hbd : ∀ s ∈ orbitTriples k1 k2 k3, s.1 ≤ 15 ∧ s.2.1 ≤ 15 ∧ s.2.2 ≤ 15 := by
        intro s hs; have := orbitTriples_sum_eq k1 k2 k3 s hs; omega
      simp only [evalHermListInt, evalHermList, Bool.true_and]
      rw [ih _ hl.2, snatAdd_toReal]
      have horb := evalOrbitInt_toReal (hevenTable16 x0) (hevenTable16 x1) (hevenTable16 x2)
        (fun a => evalHEven a ((x0 : ℝ) ^ 2)) (fun b => evalHEven b ((x1 : ℝ) ^ 2)) (fun k => evalHEven k ((x2 : ℝ) ^ 2))
        (hevenTable16_getD x0) (hevenTable16_getD x1) (hevenTable16_getD x2) (orbitTriples k1 k2 k3) (SNat.p 0) hbd
      rw [show (SNat.p 0).toReal = 0 from by simp [SNat.toReal], zero_add] at horb
      by_cases hp : ((k1 + k2 + k3) % 2 == 1) = true
      · simp only [hp, ↓reduceIte, snatNeg_toReal, snatMul_toReal, horb, evalOrbitHeven]; ring
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, snatMul_toReal, horb, evalOrbitHeven]; ring
  have h := hgen hermOrbitData (SNat.p 0) hermOrbit_deg15
  simpa [evalQHInt, Q_herm_scaled, SNat.toReal] using h

theorem evalPHInt_toReal (x0 x1 x2 : Nat) :
    (evalPHInt x0 x1 x2).toReal = P_herm_scaled (x0 : ℝ) (x1 : ℝ) (x2 : ℝ) := by
  have hgen : ∀ l acc, checkOrbitDeg15 l = true →
      (evalHermListInt false (hevenTable16 x0) (hevenTable16 x1) (hevenTable16 x2) l acc).toReal =
        acc.toReal + evalHermList false l (x0 : ℝ) (x1 : ℝ) (x2 : ℝ) := by
    intro l
    induction l with
    | nil => intro acc _; simp [evalHermListInt, evalHermList]
    | cons t rest ih =>
      intro acc hl
      rcases t with ⟨c, k1, k2, k3⟩
      simp only [checkOrbitDeg15, List.all_cons, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at hl
      have hbd : ∀ s ∈ orbitTriples k1 k2 k3, s.1 ≤ 15 ∧ s.2.1 ≤ 15 ∧ s.2.2 ≤ 15 := by
        intro s hs; have := orbitTriples_sum_eq k1 k2 k3 s hs; omega
      simp only [evalHermListInt, evalHermList, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [ih _ hl.2, snatAdd_toReal, snatMul_toReal]
      have horb := evalOrbitInt_toReal (hevenTable16 x0) (hevenTable16 x1) (hevenTable16 x2)
        (fun a => evalHEven a ((x0 : ℝ) ^ 2)) (fun b => evalHEven b ((x1 : ℝ) ^ 2)) (fun k => evalHEven k ((x2 : ℝ) ^ 2))
        (hevenTable16_getD x0) (hevenTable16_getD x1) (hevenTable16_getD x2) (orbitTriples k1 k2 k3) (SNat.p 0) hbd
      rw [show (SNat.p 0).toReal = 0 from by simp [SNat.toReal], zero_add] at horb
      rw [horb, evalOrbitHeven]; ring
  have h := hgen hermOrbitData (SNat.p 0) hermOrbit_deg15
  simpa [evalPHInt, P_herm_scaled, SNat.toReal] using h

theorem evalPMInt_toReal (x0 x1 x2 : Nat) :
    (evalPMInt x0 x1 x2).toReal = P_monom_scaled (x0 : ℝ) (x1 : ℝ) (x2 : ℝ) := by
  have hgen : ∀ l acc, checkOrbitDeg15 l = true →
      (evalHermListInt false (sqPowTable16 x0) (sqPowTable16 x1) (sqPowTable16 x2) l acc).toReal =
        acc.toReal + evalMonomList l (x0 : ℝ) (x1 : ℝ) (x2 : ℝ) := by
    intro l
    induction l with
    | nil => intro acc _; simp [evalHermListInt, evalMonomList]
    | cons t rest ih =>
      intro acc hl
      rcases t with ⟨c, k1, k2, k3⟩
      simp only [checkOrbitDeg15, List.all_cons, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at hl
      have hbd : ∀ s ∈ orbitTriples k1 k2 k3, s.1 ≤ 15 ∧ s.2.1 ≤ 15 ∧ s.2.2 ≤ 15 := by
        intro s hs; have := orbitTriples_sum_eq k1 k2 k3 s hs; omega
      simp only [evalHermListInt, evalMonomList, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [ih _ hl.2, snatAdd_toReal, snatMul_toReal]
      have horb := evalOrbitInt_toReal (sqPowTable16 x0) (sqPowTable16 x1) (sqPowTable16 x2)
        (fun a => ((x0 : ℝ) ^ 2) ^ a) (fun b => ((x1 : ℝ) ^ 2) ^ b) (fun k => ((x2 : ℝ) ^ 2) ^ k)
        (sqPowTable16_getD x0) (sqPowTable16_getD x1) (sqPowTable16_getD x2) (orbitTriples k1 k2 k3) (SNat.p 0) hbd
      rw [show (SNat.p 0).toReal = 0 from by simp [SNat.toReal], zero_add] at horb
      rw [horb, evalOrbitMonom]; ring
  have h := hgen monomOrbitData (SNat.p 0) monomOrbit_deg15
  simpa [evalPMInt, P_monom_scaled, SNat.toReal] using h

end Octahedron
