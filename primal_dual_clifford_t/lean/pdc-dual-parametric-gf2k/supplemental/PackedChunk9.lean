import Main
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace PdcPrimalGFExt
def gf2p9_target : List Nat := [
  97255424, 97255441, 97298961, 97298978, 97307682, 97307656, 97385992, 97377407,
  97386111, 114609186, 114609169, 71355409, 71355400, 121983, 34733576, 34733695,
  121856, 8831, 71346705, 114661410, 114556996, 34611840, 114661444, 71346756,
  8755234, 8694306, 8694340, 8755208, 71407624, 34734208, 50462728, 50544648,
  42156040, 42172424, 63143944, 63160328, 50544912, 63160688, 71407684, 114556945,
  63144304, 50585872, 21201264, 21201184, 42172704, 2236688, 33800200, 50585856,
  33554440, 50462976, 21225840, 34611839, 33693968, 33554816, 33800464, 2236800,
  221552, 34734088, 42156320, 21225760, 213360, 2105616, 221456, 12828960,
  12828992, 82043200, 82043136, 77816128, 8425760, 12620064, 33694080, 8464,
  8650760, 8425924, 77750560, 97377280, 8544544, 8650820, 12620228, 12587460,
  77816096, 4460996, 73734534, 4460934, 8544512, 69540294, 332230, 4526532,
  4526534, 12587264, 400774, 8458692, 77750528, 69540230, 138630, 70020,
  73734598, 2105984, 8458560, 332164, 213312, 398724, 400647, 69952,
  398599, 138501, 2759941, 2759943, 2757895, 531334, 531077, 1841797,
  1839237, 1840260, 6788, 529798, 1840518, 1841796, 1839494, 2232709,
  2232576, 2757889, 1052928, 1052672, 2622597, 526081, 525573, 2622977,
  1050368, 3147013, 3147525, 1797, 2229637, 2228612, 67110657, 69207553,
  2098944, 69338240, 131456, 67241216, 19923200, 20054400, 132224, 67109120,
  19923328, 2097284, 1049600, 67240193, 7046, 20054272, 2774021, 676869,
  529409, 69337216, 70787725, 68690061, 676997, 2774149, 69206017, 68690573,
  70787213
]
end PdcPrimalGFExt
namespace Degree9Lower
open PdcParametricGF
abbrev target := PdcPrimalGFExt.gf2p9_target
private def tbl : List (List (List Bool)) := [[[true, false, false, false, true, false, false, false, true], [true, true, false, false, false, true, false, false, false], [false, true, true, false, false, false, true, false, false], [false, false, true, true, false, false, false, true, false], [false, false, false, false, true, false, false, false, true], [true, false, false, false, false, true, false, false, false], [false, true, false, false, false, false, true, false, false], [false, false, true, false, false, false, false, true, false], [false, false, false, false, false, false, false, false, true]],
[[true, true, false, false, false, true, false, false, false], [false, true, true, false, false, false, true, false, false], [false, false, true, true, false, false, false, true, false], [false, false, false, false, true, false, false, false, true], [true, false, false, false, false, true, false, false, false], [false, true, false, false, false, false, true, false, false], [false, false, true, false, false, false, false, true, false], [false, false, false, false, false, false, false, false, true], [true, false, false, false, false, false, false, false, false]],
[[false, true, true, false, false, false, true, false, false], [false, false, true, true, false, false, false, true, false], [false, false, false, false, true, false, false, false, true], [true, false, false, false, false, true, false, false, false], [false, true, false, false, false, false, true, false, false], [false, false, true, false, false, false, false, true, false], [false, false, false, false, false, false, false, false, true], [true, false, false, false, false, false, false, false, false], [false, true, false, false, false, false, false, false, false]],
[[false, false, true, true, false, false, false, true, false], [false, false, false, false, true, false, false, false, true], [true, false, false, false, false, true, false, false, false], [false, true, false, false, false, false, true, false, false], [false, false, true, false, false, false, false, true, false], [false, false, false, false, false, false, false, false, true], [true, false, false, false, false, false, false, false, false], [false, true, false, false, false, false, false, false, false], [false, false, true, false, false, false, false, false, false]],
[[false, false, false, false, true, false, false, false, true], [true, false, false, false, false, true, false, false, false], [false, true, false, false, false, false, true, false, false], [false, false, true, false, false, false, false, true, false], [false, false, false, false, false, false, false, false, true], [true, false, false, false, false, false, false, false, false], [false, true, false, false, false, false, false, false, false], [false, false, true, false, false, false, false, false, false], [false, false, false, true, false, false, false, false, false]],
[[true, false, false, false, false, true, false, false, false], [false, true, false, false, false, false, true, false, false], [false, false, true, false, false, false, false, true, false], [false, false, false, false, false, false, false, false, true], [true, false, false, false, false, false, false, false, false], [false, true, false, false, false, false, false, false, false], [false, false, true, false, false, false, false, false, false], [false, false, false, true, false, false, false, false, false], [false, false, false, false, true, false, false, false, false]],
[[false, true, false, false, false, false, true, false, false], [false, false, true, false, false, false, false, true, false], [false, false, false, false, false, false, false, false, true], [true, false, false, false, false, false, false, false, false], [false, true, false, false, false, false, false, false, false], [false, false, true, false, false, false, false, false, false], [false, false, false, true, false, false, false, false, false], [false, false, false, false, true, false, false, false, false], [false, false, false, false, false, true, false, false, false]],
[[false, false, true, false, false, false, false, true, false], [false, false, false, false, false, false, false, false, true], [true, false, false, false, false, false, false, false, false], [false, true, false, false, false, false, false, false, false], [false, false, true, false, false, false, false, false, false], [false, false, false, true, false, false, false, false, false], [false, false, false, false, true, false, false, false, false], [false, false, false, false, false, true, false, false, false], [false, false, false, false, false, false, true, false, false]],
[[false, false, false, false, false, false, false, false, true], [true, false, false, false, false, false, false, false, false], [false, true, false, false, false, false, false, false, false], [false, false, true, false, false, false, false, false, false], [false, false, false, true, false, false, false, false, false], [false, false, false, false, true, false, false, false, false], [false, false, false, false, false, true, false, false, false], [false, false, false, false, false, false, true, false, false], [false, false, false, false, false, false, false, true, false]]]
private def bits (a : Nat) : Nat := (if a < 256 then (if a < 128 then (if a < 64 then (if a < 32 then (if a < 16 then (if a < 8 then (if a < 4 then (if a < 2 then (if a < 1 then 0 else 1285741596211100433548321) else (if a < 3 then 158349307989793668401218 else 2268951689424050105288641)) else (if a < 6 then (if a < 5 then 311985463861555291492484 else 1512634456613645060539521) else (if a < 7 then 2124774097076885772963715 else 1338915526133669934062647))) else (if a < 12 then (if a < 10 then (if a < 9 then 623961722347880051646472 else 1123835528751757339879642) else (if a < 11 then 612139640463240712424194 else 1348364893307828402974523)) else (if a < 14 then (if a < 13 then 1831705778278923572748039 else 1143936718583248095646692) else (if a < 15 then 262345225944817424382830 else 1815161347925811888916225)))) else (if a < 24 then (if a < 20 then (if a < 18 then (if a < 17 then 38997607101916791193616 else 1210107565283886045856769) else (if a < 19 then 1031670884532681032913844 else 167807871505595135105094)) else (if a < 22 then (if a < 21 then 1219566137815682860323845 else 2189774725060517990268063) else (if a < 23 then 1490178967286153385335927 else 436066469047322010379192))) else (if a < 28 then (if a < 26 then (if a < 25 then 1245559935342953013067535 else 729143993202922555888436) else (if a < 27 then 2287859629112412127831241 else 860317766959443827208300)) else (if a < 30 then (if a < 29 then 1728898525749762206562269 else 1104927589063395317337042) else (if a < 31 then 1217193423105200915221507 else 1405090989037153632210003))))) else (if a < 48 then (if a < 40 then (if a < 36 then (if a < 34 then (if a < 33 then 75634030927283107168288 else 233978722723060674300002) else (if a < 35 then 7085857821314869364738 else 319071321682870160857222)) else (if a < 38 then (if a < 37 then 2060966768727459686884457 else 679503759802908526671902) else (if a < 39 then 330893403549918388827020 else 369891010651835180020636))) else (if a < 44 then (if a < 42 then (if a < 41 then 25993797527270152743690 else 131171452188295480924214) else (if a < 43 then 755133174536175532570686 else 1302281410370196016110631)) else (if a < 46 then (if a < 45 then 564872117256983715363822 else 2246496200105354254147511) else (if a < 47 then 2078692944784979396249457 else 406527434477201495995308)))) else (if a < 56 then (if a < 52 then (if a < 50 then (if a < 49 then 1282194051106426931019551 else 82715272554581875263522) else (if a < 51 then 1455912986085534918616937 else 1208923507000825274824958)) else (if a < 54 then (if a < 53 then 953664138894916518300562 else 1499628343476307202011003) else (if a < 55 then 511695888288518104900568 else 1116749670930442873168088))) else (if a < 60 then (if a < 58 then (if a < 57 then 2255945567261919999880379 else 1926243132718076067757103) else (if a < 59 then 2202780842714581568100261 else 1097841731242080850625488)) else (if a < 62 then (if a < 61 then 16544430353111683831814 else 2354044283867065422026725) else (if a < 63 then 394700736416137166756006 else 1861254036221082621335317)))))) else (if a < 96 then (if a < 80 then (if a < 72 then (if a < 68 then (if a < 66 then (if a < 65 then 151263450168479201689664 else 1151017960210546461088742) else (if a < 67 then 463248905014039145418948 else 2407209017430398798916859)) else (if a < 70 then (if a < 69 then 9458572531796814467076 else 2051517392537306945001317) else (if a < 71 then 633420294879676866113548 else 772861654147520978164550))) else (if a < 76 then (if a < 74 then (if a < 73 then 499873806421469474277586 else 197346915091710459594834) else (if a < 75 then 142998150266951996207932 else 1084837921649840548686026)) else (if a < 78 then (if a < 77 then 1870703403395240015455257 else 831951263737688151917408) else (if a < 79 then 1946337434322454403146809 else 2182688867239203120903325)))) else (if a < 88 then (if a < 84 then (if a < 82 then (if a < 81 then 1256200253579156778275861 else 348610356252990675241106) else (if a < 83 then 255263984317519058940780 else 2276037547245364572000195)) else (if a < 86 then (if a < 85 then 294261591419435850134396 else 1614257668856521313660843) else (if a < 87 then 186715811211550418484046 else 1880161975927036829922333))) else (if a < 92 then (if a < 90 then (if a < 89 then 2333952308391686974829789 else 341524498431675805876368) else (if a < 91 then 2077506573870559519030383 else 719685420671125741421360)) else (if a < 94 then (if a < 93 then 1746613179336637015362787 else 1065929981961478526143426) else (if a < 95 then 2021966853563719217144921 else 2221688782402943590642861))))) else (if a < 112 then (if a < 104 then (if a < 100 then (if a < 98 then (if a < 97 then 1357823465839625217441599 else 1077752063828526081974472) else (if a < 99 then 160722013684280668393540 else 1050578824221043055456444)) else (if a < 102 then (if a < 101 then 1707617880366912646892755 else 1802155234788474030649339) else (if a < 103 then 1201842265373526909382908 else 1584720942418593222000543))) else (if a < 108 then (if a < 106 then (if a < 105 then 1900253951384823091074853 else 548332312113884420875240) else (if a < 107 then 1792705858615911862361335 else 2114140689634033436982399)) else (if a < 110 then (if a < 109 then 2229956385946259209242545 else 1295200168742897248015397) else (if a < 111 then 1022212312000884756104112 else 48456179633713605660692)))) else (if a < 120 then (if a < 116 then (if a < 114 then (if a < 113 then 887488675982704775256950 else 472698281186601313706952) else (if a < 115 then 225713418313467209677662 else 1936888067148297009026869)) else (if a < 118 then (if a < 117 then 1992418595621559765904459 else 1389737518674121997629261) else (if a < 119 then 2193322270182785291290529 else 518781746109832571612122))) else (if a < 124 then (if a < 122 then (if a < 121 then 28366512237752097846028 else 1824619920457608703383301) else (if a < 123 then 2294945486933726594542795 else 85092603459079921635364)) else (if a < 126 then (if a < 125 then 784683736032160720040012 else 2278410252939851034335173) else (if a < 127 then 1311730777544354485022507 else 502246512115955936612564))))))) else (if a < 192 then (if a < 160 then (if a < 144 then (if a < 136 then (if a < 132 then (if a < 130 then (if a < 129 then 302526891329759014682752 else 2058598634164605310443367) else (if a < 131 then 2297318192628213056877773 else 1182934325685164886840308)) else (if a < 134 then (if a < 133 then 926488613660046880284808 else 378160922257042121851040) else (if a < 135 then 1190015567312463252282358 else 2097600884490933604836473))) else (if a < 140 then (if a < 138 then (if a < 137 then 18907939705955283378952 else 74449977160983758404382) else (if a < 139 then 1689891704291801826275275 else 2400127775803100433474809)) else (if a < 142 then (if a < 141 then 57905546807872074572568 else 2285496110761165501046727) else (if a < 143 then 1541000968833804434683789 else 1465371549601336385320813)))) else (if a < 152 then (if a < 148 then (if a < 146 then (if a < 145 then 992673277430764241720228 else 404150103572703987280810) else (if a < 147 then 387619494788838398660772 else 870948870839604943111024)) else (if a < 150 then (if a < 149 then 1492547101849008836568953 else 2324493744875886045783257) else (if a < 151 then 956036853605397925745556 else 814222779618276044529752))) else (if a < 156 then (if a < 154 then (if a < 153 then 121712879656498666457138 else 1556354430198433847856275) else (if a < 155 then 1663897906782124262229185 else 1776166053472812567872753)) else (if a < 158 then (if a < 157 then 272976329824977465493618 else 150079391894250764303166) else (if a < 159 then 745674602004378718103610 else 2136596178943932926141577))))) else (if a < 176 then (if a < 168 then (if a < 164 then (if a < 162 then (if a < 161 then 101623212260537158642474 else 282434893340778932197494) else (if a < 163 then 690146386101005764694820 else 1548086826655119304048527)) else (if a < 166 then (if a < 165 then 1719439962233961277515737 else 699595753275163158814760) else (if a < 167 then 2134232669608682049773447 else 2381219836114738410932209))) else (if a < 172 then (if a < 170 then (if a < 169 then 1795073993161175665207289 else 555413553741182786317290) else (if a < 171 then 2019603335194880941973335 else 252886662429015957678954)) else (if a < 174 then (if a < 173 then 1577635084597278352635805 else 782311030337673720047690) else (if a < 175 then 140620819362453949836090 else 802400697733636302654290)))) else (if a < 184 then (if a < 180 then (if a < 178 then (if a < 177 then 1048201493316545546741946 else 2361125525494363787468775) else (if a < 179 then 680687813569208950227744 else 218627560492152742966108)) else (if a < 182 then (if a < 181 then 528240309625633500658654 else 2219311451498446081928363) else (if a < 183 then 1437005046379579635237985 else 1341283651680529634879289))) else (if a < 188 then (if a < 186 then (if a < 185 then 1075388545477279455189958 else 2038511274900835150560351) else (if a < 187 then 2127146811787367180408709 else 2001877159137361232608335)) else (if a < 190 then (if a < 189 then 424239770986257681139890 else 1009203886214628755548330) else (if a < 191 then 821308637439590511241306 else 2095232749928079228395383)))))) else (if a < 224 then (if a < 208 then (if a < 200 then (if a < 196 then (if a < 194 then (if a < 193 then 1509086906992108668714879 else 896938052172857517140090) else (if a < 195 then 946578281073601648935824 else 765775796326206511452996)) else (if a < 198 then (if a < 197 then 321434831018122112017288 else 1616634999761018822375341) else (if a < 199 then 889856810545559151698040 else 1226651995636997729688583))) else (if a < 204 then (if a < 202 then (if a < 201 then 999754519058063009815462 else 917039246503481134551940) else (if a < 203 then 2397759641257837705420791 else 1321189350076151299489583)) else (if a < 206 then (if a < 205 then 1192383701857725980336376 else 545964177568620618029286) else (if a < 207 then 1962877248481549985709119 else 2248864325634621231785145)))) else (if a < 216 then (if a < 212 then (if a < 210 then (if a < 209 then 1387364812979634997636939 else 1758439877397701747255273) else (if a < 211 then 2305585805187524023240657 else 1843527860163562911970317)) else (if a < 214 then (if a < 213 then 1169925899898908483631342 else 982030651115074817652894) else (if a < 215 then 603869724358900506557438 else 2265404139793716276690111))) else (if a < 220 then (if a < 218 then (if a < 217 then 2049140070648803843739491 else 309612749151073884047490) else (if a < 219 then 177257247695748951780170 else 974944793293759948288156)) else (if a < 222 then (if a < 221 then 2042058829021505478297441 else 2085774186412277761691507) else (if a < 223 then 94541970633238390547240 else 1975883361610092557309765))))) else (if a < 240 then (if a < 232 then (if a < 228 then (if a < 226 then (if a < 225 then 1767898440913502676301805 else 1682805846470487359563721) else (if a < 227 then 2154322355019044821550993 else 199719620786197459587156)) else (if a < 230 then (if a < 229 then 1653269115524492740327357 else 1607176427229222545565609) else (if a < 231 then 1462994227712833284058987 else 1519720314434959929904259))) else (if a < 236 then (if a < 234 then (if a < 233 then 358068928784786952050838 else 850859203443642360504424) else (if a < 235 then 1575262369886796945190811 else 529424372425521323540704)) else (if a < 238 then (if a < 237 then 1973510655915605557317443 else 2341038166213001441541343) else (if a < 239 then 2239414958478055486052277 else 2322130226524639418998743)))) else (if a < 248 then (if a < 244 then (if a < 242 then (if a < 241 then 1265649620753315247187737 else 670045187271111712204826) else (if a < 243 then 1236101362811156198600459 else 672417901981593657307164)) else (if a < 246 then (if a < 245 then 963122711426712795110294 else 2107059448006735071540349) else (if a < 247 then 170171389874434485068616 else 839032505364986517359458))) else (if a < 252 then (if a < 250 then (if a < 249 then 360432438120038903210904 else 55542037455028475025430) else (if a < 251 then 2143682036765247795506315 else 1253827538868674833173523)) else (if a < 254 then (if a < 253 then 1414549552552955098913879 else 1955796006854251217613885) else (if a < 255 then 1002122644587329987453096 else 726766662298424509516594)))))))) else (if a < 384 then (if a < 320 then (if a < 288 then (if a < 272 then (if a < 264 then (if a < 260 then (if a < 258 then (if a < 257 then 605053782641925843059456 else 1292822837838399201643555) else (if a < 259 then 1699350267807602755321807 else 823681343134077511233628)) else (if a < 262 then (if a < 261 then 972572078583278540843162 else 433698343518053957949622) else (if a < 263 then 2363493660039626515522793 else 1304649535917055716927273))) else (if a < 268 then (if a < 266 then (if a < 265 then 644051389743842634253072 else 1134478155067447166600160) else (if a < 267 then 756317232810405044749120 else 1272735478574630116552475)) else (if a < 270 then (if a < 269 then 2372952223555427444569325 else 1275108193285112061654813) else (if a < 271 then 575503221154736480176370 else 907580673971684857742208)))) else (if a < 280 then (if a < 276 then (if a < 274 then (if a < 273 then 1246741681047359963808785 else 2416667580946199727963391) else (if a < 275 then 1350742224212326449346365 else 1162844658271610118189292)) else (if a < 278 then (if a < 277 then 2170866785372155967725463 else 1153386094755809189142760) else (if a < 279 then 1180557003796662323235826 else 328520688839436981382026))) else (if a < 284 then (if a < 282 then (if a < 281 then 1322375711974574351500337 else 1368456873273679714257987) else (if a < 283 then 2153140609297044072316047 else 791769593853475186751566)) else (if a < 286 then (if a < 285 then 1877789261216554884819995 else 1858881321510600676232979) else (if a < 287 then 1726525820055275744227291 else 206805478607511926298710))))) else (if a < 304 then (if a < 296 then (if a < 292 then (if a < 290 then (if a < 289 then 1985332737800245299192905 else 2344585720351264492980193) else (if a < 291 then 2012517477373566475261781 else 337979261371233258191758)) else (if a < 294 then (if a < 293 then 775225172516359253336136 else 965486220761963671478424) else (if a < 295 then 1739531937709338649920737 else 1114386152579196246383574))) else (if a < 300 then (if a < 298 then (if a < 297 then 1783247295100110933314803 else 1804532556676976594253821) else (if a < 299 then 1029293553628183524199346 else 1595349729168158216326307)) else (if a < 302 then (if a < 301 then 1909703318558980485194793 else 1748990501225139578967269) else (if a < 303 then 417158529358958913044656 else 489242702523716709465038)))) else (if a < 312 then (if a < 308 then (if a < 306 then (if a < 305 then 236356044611563775561828 else 367518295941353772575642) else (if a < 307 then 697227627728304532790054 else 2070425332243261153588333)) else (if a < 310 then (if a < 309 then 914666531792999727106946 else 46083464923231660558354) else (if a < 311 then 1141559396694745532042210 else 857940445070940725946474))) else (if a < 316 then (if a < 314 then (if a < 313 then 538882935941322252587236 else 1133294092267558268926174) else (if a < 315 then 1502005665364810303272829 else 1396823376495436464340815)) else (if a < 318 then (if a < 317 then 275353651713480566755444 else 1660350357151791508422591) else (if a < 319 then 651137247565157503617810 else 631047580169194921011210)))))) else (if a < 352 then (if a < 336 then (if a < 328 then (if a < 324 then (if a < 322 then (if a < 321 then 1407463694731640632202325 else 1041120251689246778646712) else (if a < 323 then 557790875629685349921772 else 1011581217119126264262828)) else (if a < 326 then (if a < 325 then 1380278955158320530925385 else 284803027903634383430520) else (if a < 327 then 1887247833748351699287071 else 1068302687655964988478404))) else (if a < 332 then (if a < 330 then (if a < 329 then 2237037627573557977337779 else 1199464943485024345778426) else (if a < 331 then 190261057270395992883280 else 445525041579118287188924)) else (if a < 334 then (if a < 333 then 1850613717984877781335055 else 596788482731602141115388) else (if a < 335 then 2351666961978562858422243 else 736225234830221323983670)))) else (if a < 344 then (if a < 340 then (if a < 338 then (if a < 337 then 2388301077742036776374259 else 716135567434258741377070) else (if a < 339 then 2315044368703324952287189 else 67364119339668889039644)) else (if a < 342 then (if a < 341 then 1623716241388317590470575 else 2209862084341880336195495) else (if a < 343 then 1709990586061399109227733 else 1650891784619995231612859))) else (if a < 348 then (if a < 346 then (if a < 345 then 1953418675949753171242043 else 1982969219431407024021319) else (if a < 347 then 350983070963472082686100 else 587329919215801212068856)) else (if a < 350 then (if a < 349 then 1483097725658855019893877 else 1331834284506371165967413) else (if a < 351 then 1597727060072655725040805 else 2212230209871147313833129))))) else (if a < 368 then (if a < 360 then (if a < 356 then (if a < 354 then (if a < 353 then 880407434355406409814900 else 924125104324796003916678) else (if a < 355 then 2304404050449527523589327 else 1735984383571076673273823)) else (if a < 358 then (if a < 357 then 1361371015452365247546433 else 1094296485165641477732558) else (if a < 359 then 1643810542992696463517625 else 990295946526266733005730))) else (if a < 364 then (if a < 362 then (if a < 361 then 2258322898166417508594877 else 385242163884340889946274) else (if a < 363 then 811859261249437769358166 else 1822247205747126758280963)) else (if a < 366 then (if a < 365 then 460876199319552683083970 else 1868339894042397490700055) else (if a < 367 then 1480720403770351918632051 else 521154451804319033947100)))) else (if a < 376 then (if a < 372 then (if a < 370 then (if a < 369 then 2146054751475729202951309 else 943033044013158026459278) else (if a < 371 then 452606283206417055284158 else 1624902603304333366183089)) else (if a < 374 then (if a < 373 then 1841155145453080966867979 else 1229015504989841329235721) else (if a < 375 then 376976868473150049385374 else 2173230294707406844093593))) else (if a < 380 then (if a < 378 then (if a < 377 then 841409827253489618621284 else 706676994902461926909994) else (if a < 379 then 804773403428123302646612 else 1966424798094291090605889)) else (if a < 382 then (if a < 381 then 426617101890755189854388 else 265895088197679100051568) else (if a < 383 then 1774979682540801041743855 else 1765521119025000112697323))))))) else (if a < 448 then (if a < 416 then (if a < 400 then (if a < 392 then (if a < 388 then (if a < 386 then (if a < 385 then 1811613798304274959695871 else 584961784670537409222902) else (if a < 387 then 577880543043239043780852 else 1370829578968166714250309)) else (if a < 390 then (if a < 389 then 1890795378853026276607777 else 1604808301699954493136039) else (if a < 391 then 1531542396302008157874057 else 1916784560186279253290027))) else (if a < 396 then (if a < 394 then (if a < 393 then 1851795463689285806868241 else 1018662458746425032358062) else (if a < 395 then 2029052711385033683856475 else 653509962275639448720148)) else (if a < 398 then (if a < 397 then 568421979527438114734320 else 1238474077521638143702797) else (if a < 399 then 35452370059066967210766 else 453790341498238216372416)))) else (if a < 408 then (if a < 404 then (if a < 402 then (if a < 401 then 1994791301316046765896781 else 1038752126159979801009078) else (if a < 403 then 1834069287631766097503241 else 1634361175836129642992821)) else (if a < 406 then (if a < 405 then 2380033465182725810011375 else 1907335193012121859170087) else (if a < 407 then 1433457492258910382292831 else 1522093029145441337349253))) else (if a < 412 then (if a < 410 then (if a < 409 then 1173475762169363957793776 else 1377915436789481180961863) else (if a < 411 then 1087210627344327011021004 else 2370574901666924880964843)) else (if a < 414 then (if a < 413 then 301342833046734215576446 else 2003058913857765008557905) else (if a < 415 then 878030112466903308553074 else 1453544851522679467383911))))) else (if a < 432 then (if a < 424 then (if a < 420 then (if a < 418 then (if a < 417 then 1565813002730230124666007 else 640506152700991735478286) else (if a < 419 then 2312671663008838489952211 else 1426371634437595915581277)) else (if a < 422 then (if a < 421 then 2200403511810084059385763 else 899315374061360618401916) else (if a < 423 then 64991404629186943937306 else 1107300294757881779672020))) else (if a < 428 then (if a < 426 then (if a < 425 then 1126208234446243802214620 else 509332369937270403324118) else (if a < 427 then 748051932908876764475452 else 536505614052819688982754)) else (if a < 430 then (if a < 429 then 2409586339318901362521341 else 830767200955391977945182) else (if a < 431 then 906396615688658983843966 else 2180316152528721713458331)))) else (if a < 440 then (if a < 436 then (if a < 434 then (if a < 433 then 1680442328119239657987271 else 209168996976351276262232) else (if a < 435 then 614512355173722657526532 else 482156844702402242753484)) else (if a < 438 then (if a < 437 then 1558727144908915255301269 else 983214704898967964910496) else (if a < 439 then 738593360377079950008376 else 2088151508300780862953333))) else (if a < 444 then (if a < 442 then (if a < 441 then 1670983764603438728940739 else 1472452791228634750762863) else (if a < 443 then 1756071742852437944409319 else 1700532022545598180181201)) else (if a < 446 then (if a < 445 then 1398005131215839165498449 else 2117688239255570903598977) else (if a < 447 then 1538628254123323027238795 else 867399008586742192650350)))))) else (if a < 480 then (if a < 464 then (if a < 456 then (if a < 452 then (if a < 450 then (if a < 449 then 2331579602697200512494811 else 216254854797665742973786) else (if a < 451 then 2161408212840359690915731 else 763403090631719511460674)) else (if a < 454 then (if a < 453 then 1897876620480325044703011 else 2390678399630539339978741) else (if a < 455 then 397068861945405219185576 else 1934510736243798962655027))) else (if a < 460 then (if a < 458 then (if a < 457 then 2104682126118231970278523 else 687769055196507718322978) else (if a < 459 then 2010144771679079475269459 else 2163780927550841098360725)) else (if a < 462 then (if a < 461 then 1717076443882713575939287 else 933574471481361749649546) else (if a < 463 then 621598212995037526891270 else 226897481095762308857952)))) else (if a < 472 then (if a < 468 then (if a < 466 then (if a < 465 then 709054325806959973281836 else 243437286238862141003878) else (if a < 467 then 492787948600155007566032 else 443147710674620778474426)) else (if a < 470 then (if a < 469 then 1943969308775595777122103 else 245805420801717592236904) else (if a < 471 then 1058844124140164059431872 else 1641442417463428411088055))) else (if a < 476 then (if a < 474 then (if a < 473 then 1529178886966756206713991 else 111081784792333973109550) else (if a < 475 then 1057660065848341823551678 else 1160467336383107554584810)) else (if a < 478 then (if a < 477 then 2068048010354758052326507 else 1473639162143053553190001) else (if a < 479 then 2228770024030242358738095 else 1692264409986288288610253))))) else (if a < 496 then (if a < 488 then (if a < 484 then (if a < 482 then (if a < 481 then 1329456953601873119595571 else 2031425417079520683848797) else (if a < 483 then 124090210560996712828980 else 1423998928743108915588955)) else (if a < 486 then (if a < 485 then 1263286111400471647640599 else 1785624616988613496919285) else (if a < 487 then 133539577735155181740856 else 848491068880787984063334))) else (if a < 492 then (if a < 490 then (if a < 489 then 1919161891090777299661869 else 1588268487540859448231073) else (if a < 491 then 594411160843099577510906 else 1568176512065482075826073)) else (if a < 494 then (if a < 493 then 1549268572377118978491537 else 479784139007915780418506) else (if a < 495 then 1673356470297925191275717 else 114631638029199898361904)))) else (if a < 504 then (if a < 500 then (if a < 498 then (if a < 497 then 1927429494616500194559793 else 1444086288006878000680035) else (if a < 499 then 104000543165035205014316 else 470334762835353612130502)) else (if a < 502 then (if a < 501 then 660595820096954318084886 else 1416913070921794448877401) else (if a < 503 then 92173845086378689730598 else 935947186191843157094540))) else (if a < 508 then (if a < 506 then (if a < 505 then 413608676104500264090542 else 1314108108448852531394349) else (if a < 507 then 291884269530932748872570 else 1631983844931632134278323)) else (if a < 510 then (if a < 509 then 795314839912321835942736 else 179629953390235951772492) else (if a < 511 then 1446463609895381101941861 else 662959329449796842840088)))))))))
private def matrix (a : Nat) : Array (Array Bool) :=
  Array.ofFn (n := 9) fun r => Array.ofFn (n := 9) fun c => (bits a).testBit (r.val * 9 + c.val)
private def invs : Array (Array (Array Bool)) := Array.ofFn (n := 512) fun i => matrix i.val
theorem tripartite_certificate : checkTripartite 9 target = true := by decide +kernel
theorem table_certificate : sliceTable 9 target = tbl := by decide +kernel
private def cell (aMask : Nat) (wa : Array (Array Bool)) : Bool :=
  let k := 9
  let pow2 := Array.ofFn (n := k) fun i : Fin k => 2 ^ i.val
  let ma := Array.ofFn (n := k) fun l : Fin k =>
    Array.ofFn (n := k) fun j : Fin k =>
      (List.range k).foldl (fun acc i =>
        if bitPow aMask (pow2.getD i 0) then
          xor acc (((tbl.getD i []).getD j.val []).getD l.val false)
        else acc) false
  (List.range k).all fun r =>
    let wr := wa.getD r #[]
    (List.range k).all fun c =>
      let prod := (List.range k).foldl (fun acc l =>
        xor acc (wr.getD l false && (ma.getD l #[]).getD c false)) false
      prod == (r == c)
private def one (a0 : Nat) := cell (a0 + 1) (matrix (a0 + 1))
private theorem lookup (a : Nat) (ha : a < 512) :
    invs.getD a #[] = matrix a := by simp [invs, Array.getD, ha]
private theorem check_of_one (h : (List.range 511).all one = true) :
    checkInvWitness 9 tbl invs = true := by
  unfold checkInvWitness
  apply List.all_eq_true.mpr
  intro a0 ha
  have hlt : a0 + 1 < 512 := by
    have : a0 < 511 := List.mem_range.mp ha
    omega
  change cell (a0 + 1) (invs.getD (a0 + 1) #[]) = true
  rw [lookup _ hlt]
  exact List.all_eq_true.mp h a0 ha
private def block0 : List Nat := [0, 1, 2, 3]
private theorem g0 : block0.all one = true := by decide +kernel
private def block1 : List Nat := [4, 5, 6, 7]
private theorem g1 : block1.all one = true := by decide +kernel
private def block2 : List Nat := [8, 9, 10, 11]
private theorem g2 : block2.all one = true := by decide +kernel
private def block3 : List Nat := [12, 13, 14, 15]
private theorem g3 : block3.all one = true := by decide +kernel
private def block4 : List Nat := [16, 17, 18, 19]
private theorem g4 : block4.all one = true := by decide +kernel
private def block5 : List Nat := [20, 21, 22, 23]
private theorem g5 : block5.all one = true := by decide +kernel
private def block6 : List Nat := [24, 25, 26, 27]
private theorem g6 : block6.all one = true := by decide +kernel
private def block7 : List Nat := [28, 29, 30, 31]
private theorem g7 : block7.all one = true := by decide +kernel
private def block8 : List Nat := [32, 33, 34, 35]
private theorem g8 : block8.all one = true := by decide +kernel
private def block9 : List Nat := [36, 37, 38, 39]
private theorem g9 : block9.all one = true := by decide +kernel
private def block10 : List Nat := [40, 41, 42, 43]
private theorem g10 : block10.all one = true := by decide +kernel
private def block11 : List Nat := [44, 45, 46, 47]
private theorem g11 : block11.all one = true := by decide +kernel
private def block12 : List Nat := [48, 49, 50, 51]
private theorem g12 : block12.all one = true := by decide +kernel
private def block13 : List Nat := [52, 53, 54, 55]
private theorem g13 : block13.all one = true := by decide +kernel
private def block14 : List Nat := [56, 57, 58, 59]
private theorem g14 : block14.all one = true := by decide +kernel
private def block15 : List Nat := [60, 61, 62, 63]
private theorem g15 : block15.all one = true := by decide +kernel
private def block16 : List Nat := [64, 65, 66, 67]
private theorem g16 : block16.all one = true := by decide +kernel
private def block17 : List Nat := [68, 69, 70, 71]
private theorem g17 : block17.all one = true := by decide +kernel
private def block18 : List Nat := [72, 73, 74, 75]
private theorem g18 : block18.all one = true := by decide +kernel
private def block19 : List Nat := [76, 77, 78, 79]
private theorem g19 : block19.all one = true := by decide +kernel
private def block20 : List Nat := [80, 81, 82, 83]
private theorem g20 : block20.all one = true := by decide +kernel
private def block21 : List Nat := [84, 85, 86, 87]
private theorem g21 : block21.all one = true := by decide +kernel
private def block22 : List Nat := [88, 89, 90, 91]
private theorem g22 : block22.all one = true := by decide +kernel
private def block23 : List Nat := [92, 93, 94, 95]
private theorem g23 : block23.all one = true := by decide +kernel
private def block24 : List Nat := [96, 97, 98, 99]
private theorem g24 : block24.all one = true := by decide +kernel
private def block25 : List Nat := [100, 101, 102, 103]
private theorem g25 : block25.all one = true := by decide +kernel
private def block26 : List Nat := [104, 105, 106, 107]
private theorem g26 : block26.all one = true := by decide +kernel
private def block27 : List Nat := [108, 109, 110, 111]
private theorem g27 : block27.all one = true := by decide +kernel
private def block28 : List Nat := [112, 113, 114, 115]
private theorem g28 : block28.all one = true := by decide +kernel
private def block29 : List Nat := [116, 117, 118, 119]
private theorem g29 : block29.all one = true := by decide +kernel
private def block30 : List Nat := [120, 121, 122, 123]
private theorem g30 : block30.all one = true := by decide +kernel
private def block31 : List Nat := [124, 125, 126, 127]
private theorem g31 : block31.all one = true := by decide +kernel
private def block32 : List Nat := [128, 129, 130, 131]
private theorem g32 : block32.all one = true := by decide +kernel
private def block33 : List Nat := [132, 133, 134, 135]
private theorem g33 : block33.all one = true := by decide +kernel
private def block34 : List Nat := [136, 137, 138, 139]
private theorem g34 : block34.all one = true := by decide +kernel
private def block35 : List Nat := [140, 141, 142, 143]
private theorem g35 : block35.all one = true := by decide +kernel
private def block36 : List Nat := [144, 145, 146, 147]
private theorem g36 : block36.all one = true := by decide +kernel
private def block37 : List Nat := [148, 149, 150, 151]
private theorem g37 : block37.all one = true := by decide +kernel
private def block38 : List Nat := [152, 153, 154, 155]
private theorem g38 : block38.all one = true := by decide +kernel
private def block39 : List Nat := [156, 157, 158, 159]
private theorem g39 : block39.all one = true := by decide +kernel
private def block40 : List Nat := [160, 161, 162, 163]
private theorem g40 : block40.all one = true := by decide +kernel
private def block41 : List Nat := [164, 165, 166, 167]
private theorem g41 : block41.all one = true := by decide +kernel
private def block42 : List Nat := [168, 169, 170, 171]
private theorem g42 : block42.all one = true := by decide +kernel
private def block43 : List Nat := [172, 173, 174, 175]
private theorem g43 : block43.all one = true := by decide +kernel
private def block44 : List Nat := [176, 177, 178, 179]
private theorem g44 : block44.all one = true := by decide +kernel
private def block45 : List Nat := [180, 181, 182, 183]
private theorem g45 : block45.all one = true := by decide +kernel
private def block46 : List Nat := [184, 185, 186, 187]
private theorem g46 : block46.all one = true := by decide +kernel
private def block47 : List Nat := [188, 189, 190, 191]
private theorem g47 : block47.all one = true := by decide +kernel
private def block48 : List Nat := [192, 193, 194, 195]
private theorem g48 : block48.all one = true := by decide +kernel
private def block49 : List Nat := [196, 197, 198, 199]
private theorem g49 : block49.all one = true := by decide +kernel
private def block50 : List Nat := [200, 201, 202, 203]
private theorem g50 : block50.all one = true := by decide +kernel
private def block51 : List Nat := [204, 205, 206, 207]
private theorem g51 : block51.all one = true := by decide +kernel
private def block52 : List Nat := [208, 209, 210, 211]
private theorem g52 : block52.all one = true := by decide +kernel
private def block53 : List Nat := [212, 213, 214, 215]
private theorem g53 : block53.all one = true := by decide +kernel
private def block54 : List Nat := [216, 217, 218, 219]
private theorem g54 : block54.all one = true := by decide +kernel
private def block55 : List Nat := [220, 221, 222, 223]
private theorem g55 : block55.all one = true := by decide +kernel
private def block56 : List Nat := [224, 225, 226, 227]
private theorem g56 : block56.all one = true := by decide +kernel
private def block57 : List Nat := [228, 229, 230, 231]
private theorem g57 : block57.all one = true := by decide +kernel
private def block58 : List Nat := [232, 233, 234, 235]
private theorem g58 : block58.all one = true := by decide +kernel
private def block59 : List Nat := [236, 237, 238, 239]
private theorem g59 : block59.all one = true := by decide +kernel
private def block60 : List Nat := [240, 241, 242, 243]
private theorem g60 : block60.all one = true := by decide +kernel
private def block61 : List Nat := [244, 245, 246, 247]
private theorem g61 : block61.all one = true := by decide +kernel
private def block62 : List Nat := [248, 249, 250, 251]
private theorem g62 : block62.all one = true := by decide +kernel
private def block63 : List Nat := [252, 253, 254, 255]
private theorem g63 : block63.all one = true := by decide +kernel
private def block64 : List Nat := [256, 257, 258, 259]
private theorem g64 : block64.all one = true := by decide +kernel
private def block65 : List Nat := [260, 261, 262, 263]
private theorem g65 : block65.all one = true := by decide +kernel
private def block66 : List Nat := [264, 265, 266, 267]
private theorem g66 : block66.all one = true := by decide +kernel
private def block67 : List Nat := [268, 269, 270, 271]
private theorem g67 : block67.all one = true := by decide +kernel
private def block68 : List Nat := [272, 273, 274, 275]
private theorem g68 : block68.all one = true := by decide +kernel
private def block69 : List Nat := [276, 277, 278, 279]
private theorem g69 : block69.all one = true := by decide +kernel
private def block70 : List Nat := [280, 281, 282, 283]
private theorem g70 : block70.all one = true := by decide +kernel
private def block71 : List Nat := [284, 285, 286, 287]
private theorem g71 : block71.all one = true := by decide +kernel
private def block72 : List Nat := [288, 289, 290, 291]
private theorem g72 : block72.all one = true := by decide +kernel
private def block73 : List Nat := [292, 293, 294, 295]
private theorem g73 : block73.all one = true := by decide +kernel
private def block74 : List Nat := [296, 297, 298, 299]
private theorem g74 : block74.all one = true := by decide +kernel
private def block75 : List Nat := [300, 301, 302, 303]
private theorem g75 : block75.all one = true := by decide +kernel
private def block76 : List Nat := [304, 305, 306, 307]
private theorem g76 : block76.all one = true := by decide +kernel
private def block77 : List Nat := [308, 309, 310, 311]
private theorem g77 : block77.all one = true := by decide +kernel
private def block78 : List Nat := [312, 313, 314, 315]
private theorem g78 : block78.all one = true := by decide +kernel
private def block79 : List Nat := [316, 317, 318, 319]
private theorem g79 : block79.all one = true := by decide +kernel
private def block80 : List Nat := [320, 321, 322, 323]
private theorem g80 : block80.all one = true := by decide +kernel
private def block81 : List Nat := [324, 325, 326, 327]
private theorem g81 : block81.all one = true := by decide +kernel
private def block82 : List Nat := [328, 329, 330, 331]
private theorem g82 : block82.all one = true := by decide +kernel
private def block83 : List Nat := [332, 333, 334, 335]
private theorem g83 : block83.all one = true := by decide +kernel
private def block84 : List Nat := [336, 337, 338, 339]
private theorem g84 : block84.all one = true := by decide +kernel
private def block85 : List Nat := [340, 341, 342, 343]
private theorem g85 : block85.all one = true := by decide +kernel
private def block86 : List Nat := [344, 345, 346, 347]
private theorem g86 : block86.all one = true := by decide +kernel
private def block87 : List Nat := [348, 349, 350, 351]
private theorem g87 : block87.all one = true := by decide +kernel
private def block88 : List Nat := [352, 353, 354, 355]
private theorem g88 : block88.all one = true := by decide +kernel
private def block89 : List Nat := [356, 357, 358, 359]
private theorem g89 : block89.all one = true := by decide +kernel
private def block90 : List Nat := [360, 361, 362, 363]
private theorem g90 : block90.all one = true := by decide +kernel
private def block91 : List Nat := [364, 365, 366, 367]
private theorem g91 : block91.all one = true := by decide +kernel
private def block92 : List Nat := [368, 369, 370, 371]
private theorem g92 : block92.all one = true := by decide +kernel
private def block93 : List Nat := [372, 373, 374, 375]
private theorem g93 : block93.all one = true := by decide +kernel
private def block94 : List Nat := [376, 377, 378, 379]
private theorem g94 : block94.all one = true := by decide +kernel
private def block95 : List Nat := [380, 381, 382, 383]
private theorem g95 : block95.all one = true := by decide +kernel
private def block96 : List Nat := [384, 385, 386, 387]
private theorem g96 : block96.all one = true := by decide +kernel
private def block97 : List Nat := [388, 389, 390, 391]
private theorem g97 : block97.all one = true := by decide +kernel
private def block98 : List Nat := [392, 393, 394, 395]
private theorem g98 : block98.all one = true := by decide +kernel
private def block99 : List Nat := [396, 397, 398, 399]
private theorem g99 : block99.all one = true := by decide +kernel
private def block100 : List Nat := [400, 401, 402, 403]
private theorem g100 : block100.all one = true := by decide +kernel
private def block101 : List Nat := [404, 405, 406, 407]
private theorem g101 : block101.all one = true := by decide +kernel
private def block102 : List Nat := [408, 409, 410, 411]
private theorem g102 : block102.all one = true := by decide +kernel
private def block103 : List Nat := [412, 413, 414, 415]
private theorem g103 : block103.all one = true := by decide +kernel
private def block104 : List Nat := [416, 417, 418, 419]
private theorem g104 : block104.all one = true := by decide +kernel
private def block105 : List Nat := [420, 421, 422, 423]
private theorem g105 : block105.all one = true := by decide +kernel
private def block106 : List Nat := [424, 425, 426, 427]
private theorem g106 : block106.all one = true := by decide +kernel
private def block107 : List Nat := [428, 429, 430, 431]
private theorem g107 : block107.all one = true := by decide +kernel
private def block108 : List Nat := [432, 433, 434, 435]
private theorem g108 : block108.all one = true := by decide +kernel
private def block109 : List Nat := [436, 437, 438, 439]
private theorem g109 : block109.all one = true := by decide +kernel
private def block110 : List Nat := [440, 441, 442, 443]
private theorem g110 : block110.all one = true := by decide +kernel
private def block111 : List Nat := [444, 445, 446, 447]
private theorem g111 : block111.all one = true := by decide +kernel
private def block112 : List Nat := [448, 449, 450, 451]
private theorem g112 : block112.all one = true := by decide +kernel
private def block113 : List Nat := [452, 453, 454, 455]
private theorem g113 : block113.all one = true := by decide +kernel
private def block114 : List Nat := [456, 457, 458, 459]
private theorem g114 : block114.all one = true := by decide +kernel
private def block115 : List Nat := [460, 461, 462, 463]
private theorem g115 : block115.all one = true := by decide +kernel
private def block116 : List Nat := [464, 465, 466, 467]
private theorem g116 : block116.all one = true := by decide +kernel
private def block117 : List Nat := [468, 469, 470, 471]
private theorem g117 : block117.all one = true := by decide +kernel
private def block118 : List Nat := [472, 473, 474, 475]
private theorem g118 : block118.all one = true := by decide +kernel
private def block119 : List Nat := [476, 477, 478, 479]
private theorem g119 : block119.all one = true := by decide +kernel
private def block120 : List Nat := [480, 481, 482, 483]
private theorem g120 : block120.all one = true := by decide +kernel
private def block121 : List Nat := [484, 485, 486, 487]
private theorem g121 : block121.all one = true := by decide +kernel
private def block122 : List Nat := [488, 489, 490, 491]
private theorem g122 : block122.all one = true := by decide +kernel
private def block123 : List Nat := [492, 493, 494, 495]
private theorem g123 : block123.all one = true := by decide +kernel
private def block124 : List Nat := [496, 497, 498, 499]
private theorem g124 : block124.all one = true := by decide +kernel
private def block125 : List Nat := [500, 501, 502, 503]
private theorem g125 : block125.all one = true := by decide +kernel
private def block126 : List Nat := [504, 505, 506, 507]
private theorem g126 : block126.all one = true := by decide +kernel
private def block127 : List Nat := [508, 509, 510]
private theorem g127 : block127.all one = true := by decide +kernel
private def group0 : List Nat := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15
private theorem gg0 : group0.all one = true := by simp only [group0, List.all_append, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, Bool.true_and]

private def group1 : List Nat := block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31
private theorem gg1 : group1.all one = true := by simp only [group1, List.all_append, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, Bool.true_and]

private def group2 : List Nat := block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45 ++ block46 ++ block47
private theorem gg2 : group2.all one = true := by simp only [group2, List.all_append, g32, g33, g34, g35, g36, g37, g38, g39, g40, g41, g42, g43, g44, g45, g46, g47, Bool.true_and]

private def group3 : List Nat := block48 ++ block49 ++ block50 ++ block51 ++ block52 ++ block53 ++ block54 ++ block55 ++ block56 ++ block57 ++ block58 ++ block59 ++ block60 ++ block61 ++ block62 ++ block63
private theorem gg3 : group3.all one = true := by simp only [group3, List.all_append, g48, g49, g50, g51, g52, g53, g54, g55, g56, g57, g58, g59, g60, g61, g62, g63, Bool.true_and]

private def group4 : List Nat := block64 ++ block65 ++ block66 ++ block67 ++ block68 ++ block69 ++ block70 ++ block71 ++ block72 ++ block73 ++ block74 ++ block75 ++ block76 ++ block77 ++ block78 ++ block79
private theorem gg4 : group4.all one = true := by simp only [group4, List.all_append, g64, g65, g66, g67, g68, g69, g70, g71, g72, g73, g74, g75, g76, g77, g78, g79, Bool.true_and]

private def group5 : List Nat := block80 ++ block81 ++ block82 ++ block83 ++ block84 ++ block85 ++ block86 ++ block87 ++ block88 ++ block89 ++ block90 ++ block91 ++ block92 ++ block93 ++ block94 ++ block95
private theorem gg5 : group5.all one = true := by simp only [group5, List.all_append, g80, g81, g82, g83, g84, g85, g86, g87, g88, g89, g90, g91, g92, g93, g94, g95, Bool.true_and]

private def group6 : List Nat := block96 ++ block97 ++ block98 ++ block99 ++ block100 ++ block101 ++ block102 ++ block103 ++ block104 ++ block105 ++ block106 ++ block107 ++ block108 ++ block109 ++ block110 ++ block111
private theorem gg6 : group6.all one = true := by simp only [group6, List.all_append, g96, g97, g98, g99, g100, g101, g102, g103, g104, g105, g106, g107, g108, g109, g110, g111, Bool.true_and]

private def group7 : List Nat := block112 ++ block113 ++ block114 ++ block115 ++ block116 ++ block117 ++ block118 ++ block119 ++ block120 ++ block121 ++ block122 ++ block123 ++ block124 ++ block125 ++ block126 ++ block127
private theorem gg7 : group7.all one = true := by simp only [group7, List.all_append, g112, g113, g114, g115, g116, g117, g118, g119, g120, g121, g122, g123, g124, g125, g126, g127, Bool.true_and]

private theorem range_groups : List.range 511 = group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 := by decide +kernel
theorem inverse_certificate : checkInvWitness 9 tbl invs = true := by
  apply check_of_one
  rw [range_groups]
  simp only [List.all_append, gg0, gg1, gg2, gg3, gg4, gg5, gg6, gg7, Bool.true_and]
theorem frozen_lower (cols : List Nat) (h : HasSameSignature 27 target cols) :
    63 ≤ cols.length :=
  gf2k_universal_seven_k_lower_bound 9 (by decide) target cols
    (tripartite_of_checkTripartite 9 (by decide) target tripartite_certificate)
    (nodiv_bool_of_invWitness 9 target tbl invs table_certificate inverse_certificate) h
#print axioms frozen_lower
end Degree9Lower
