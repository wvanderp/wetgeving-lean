import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Strafbepaling
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.GeweldZedenMensenhandel

/-!
# Wetboek van Strafrecht, Boek 2, titel XIV: misdrijven tegen de zeden (art. 239–254a)

Bron: BWBR0001854, toestand 1 januari 2024, geldend op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0001854/2024-02-09>

Dit is de tekst van vóór de Wet seksuele misdrijven, die op 1 juli 2024 in werking trad. Art. 241 en 250a gelden niet meer.
De bestanddelen staan er zoals de wet ze noemt; leeftijden zijn in jaren.
-/

namespace Wetgeving.WetboekVanStrafrecht

/-! ## Art. 239–240c: openbaarheid en afbeeldingen -/

/-- Art. 239: schennis van de eerbaarheid. -/
@[artikel "239"]
def art239 : Strafbepaling := strafbaar sr!"239" 0 (gevangenisOfBoete (maand 3) .tweede)

/-- Art. 239: de plaats. -/
@[artikel "239"]
inductive Schennisplaats where
  /-- 1° -/ | openbaarVerkeer
  /-- 2°: een andere openbare plaats. -/ | andereOpenbarePlaats (toegankelijkOnder16 : Bool)
  /-- 3°: een niet openbare plaats. -/ | nietOpenbaar (anderZijnsOndanksAanwezig : Bool)
  deriving DecidableEq, Repr

/-- Art. 239: is de schennis op deze plaats strafbaar? -/
@[artikel "239"]
def Schennisplaats.strafbaar : Schennisplaats → Bool
  | .openbaarVerkeer => true
  | .andereOpenbarePlaats t => t
  | .nietOpenbaar a => a

/-- Art. 240: een voor de eerbaarheid aanstotelijke afbeelding openlijk tonen of ongevraagd toezenden. -/
@[artikel "240"]
def art240 : Strafbepaling := strafbaar sr!"240" 0 (gevangenisOfBoete (maand 2) .derde)
/-- Art. 240: de bestanddelen. -/
@[artikel "240"]
def art240_vervuld (aanstotelijk weetOfErnstigVermoeden openlijkAanOpenbareWeg ongevraagdToegezonden : Bool) : Bool :=
  aanstotelijk && weetOfErnstigVermoeden && (openlijkAanOpenbareWeg || ongevraagdToegezonden)

/-- Art. 240a: een schadelijke afbeelding aan iemand onder de zestien verstrekken of tonen. -/
@[artikel "240a"]
def art240a : Strafbepaling := strafbaar sr!"240a" 0 (gevangenisOfBoete (jaar 1) .vierde)
/-- Art. 240a: hij weet of moet vermoeden dat de minderjarige jonger dan zestien is. -/
@[artikel "240a"]
def art240a_vervuld (schadelijkOnder16 verstrektOfVertoond weetOfMoetVermoeden : Bool) (leeftijd : Nat) : Bool :=
  schadelijkOnder16 && verstrektOfVertoond && weetOfMoetVermoeden && decide (leeftijd < 16)

/-- Art. 240b lid 1: afbeeldingen van een seksuele gedraging waarbij iemand onder de achttien (schijnbaar) is betrokken. -/
@[artikel "240b" 1]
def art240b_lid1 : Strafbepaling := strafbaar sr!"240b" 1 (gevangenisOfBoete (jaar 4) .vijfde)
/-- Art. 240b lid 2: daarvan een beroep of gewoonte maken. -/
@[artikel "240b" 2]
def art240b_lid2 : Strafbepaling := strafbaar sr!"240b" 2 (gevangenisOfBoete (jaar 8) .vijfde)
/-- Art. 240b: welk lid geldt? De handelingen zijn verspreiden, aanbieden, openlijk tentoonstellen, vervaardigen, in-, door- of
uitvoeren, verwerven, bezitten en zich toegang verschaffen. "Kennelijk" onder de achttien volstaat. -/
@[artikel "240b" 1, artikel "240b" 2]
def art240b_toepasselijk (afbeeldingSeksueleGedraging kennelijkOnder18 handeling beroepOfGewoonte : Bool) : Option Strafbepaling :=
  (if beroepOfGewoonte then art240b_lid2 else art240b_lid1).als (afbeeldingSeksueleGedraging && kennelijkOnder18 && handeling)

/-- Art. 240c: zich of een ander middelen, inlichtingen, kennis of vaardigheden verschaffen voor een zedenmisdrijf tegen
iemand onder de zestien. -/
@[artikel "240c"]
def art240c : Strafbepaling := strafbaar sr!"240c" 0 (gevangenisOfBoete (jaar 4) .vijfde)
/-- Art. 240c: het beoogde misdrijf is art. 244 of 245, of art. 242, 243, 246, 247 of 249 tegen iemand onder de zestien. -/
@[artikel "240c"]
def art240c_vervuld (opzettelijkVerschaffenOfTrachten kennisVerwervenOfBijbrengen : Bool) (misdrijf : Artikelnr)
    (leeftijdSlachtoffer : Nat) : Bool :=
  (opzettelijkVerschaffenOfTrachten || kennisVerwervenOfBijbrengen) &&
    (srs!"244, 245".bevat misdrijf || (srs!"242, 243, 246, 247, 249".bevat misdrijf && decide (leeftijdSlachtoffer < 16)))

/-! ## Art. 242–247: verkrachting, aanranding en ontucht -/

/-- Art. 242: verkrachting. -/
@[artikel "242"]
def art242 : Strafbepaling := strafbaar sr!"242" 0 (gevangenisOfBoete (jaar 12) .vijfde)
/-- Art. 243: seksueel binnendringen bij een wilsonbekwame of weerloze. -/
@[artikel "243"]
def art243 : Strafbepaling := strafbaar sr!"243" 0 (gevangenisOfBoete (jaar 8) .vijfde)
/-- Art. 244: seksueel binnendringen bij iemand onder de twaalf. -/
@[artikel "244"]
def art244 : Strafbepaling := strafbaar sr!"244" 0 (gevangenisOfBoete (jaar 12) .vijfde)
/-- Art. 245: seksueel binnendringen bij iemand van twaalf tot zestien, buiten echt. -/
@[artikel "245"]
def art245 : Strafbepaling := strafbaar sr!"245" 0 (gevangenisOfBoete (jaar 8) .vijfde)
/-- Art. 246: feitelijke aanranding van de eerbaarheid. -/
@[artikel "246"]
def art246 : Strafbepaling := strafbaar sr!"246" 0 (gevangenisOfBoete (jaar 8) .vijfde)
/-- Art. 247: ontucht met een wilsonbekwame of weerloze, of met iemand onder de zestien. -/
@[artikel "247"]
def art247 : Strafbepaling := strafbaar sr!"247" 0 (gevangenisOfBoete (jaar 6) .vierde)

/-- De bestanddelen van art. 242–247. -/
@[artikel "242", artikel "243", artikel "244", artikel "245", artikel "246", artikel "247"]
structure Zedenfeit where
  /-- De handelingen bestaan mede uit seksueel binnendringen. -/
  binnendringen : Bool
  ontuchtig : Bool := true
  /-- Dwang door geweld, een andere feitelijkheid of bedreiging daarmee. -/
  dwang : Bool := false
  /-- De dader weet dat de ander bewusteloos, verminderd bewust of onmachtig is, of door een stoornis, aandoening of handicap
  zijn wil niet of onvolkomen kan bepalen, uiten of weerstand bieden. -/
  weetVanOnmacht : Bool := false
  leeftijd : Nat
  /-- Met elkaar gehuwd. Alleen art. 245 en 247 noemen "buiten echt". -/
  gehuwd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 242–247: alle vervulde bepalingen; bij meer dan één geldt de zwaarste (art. 55 lid 1). -/
@[artikel "242", artikel "243", artikel "244", artikel "245", artikel "246", artikel "247"]
def Zedenfeit.vervuld (f : Zedenfeit) : List Strafbepaling :=
  [(f.binnendringen && f.dwang, art242), (f.binnendringen && decide (f.leeftijd < 12), art244),
   (f.binnendringen && f.weetVanOnmacht, art243),
   (f.binnendringen && f.ontuchtig && decide (12 ≤ f.leeftijd) && decide (f.leeftijd < 16) && !f.gehuwd, art245),
   (f.ontuchtig && f.dwang, art246),
   (f.ontuchtig && (f.weetVanOnmacht || (decide (f.leeftijd < 16) && !f.gehuwd)), art247)].filterMap
    fun (b, s) => if b then some s else none

/-- **Leeftijd en onmacht tellen elk op zichzelf, zonder dwang.** Onder de zestien is elke ontuchtige handeling buiten echt
strafbaar, wat de ander ook wilde. -/
theorem zeden_onder16 (f : Zedenfeit) (ho : f.ontuchtig = true) (hl : f.leeftijd < 16) (hg : f.gehuwd = false) :
    art247 ∈ f.vervuld := by
  simp [Zedenfeit.vervuld, ho, hl, hg]

/-! ## Art. 248a–250: andere misdrijven tegen minderjarigen en afhankelijken -/

/-- Art. 248a: een minderjarige, of wie zich zo voordoet, tot ontucht bewegen. -/
@[artikel "248a"]
def art248a : Strafbepaling := strafbaar sr!"248a" 0 (gevangenisOfBoete (jaar 4) .vierde)
/-- Art. 248b: ontucht met iemand van zestien of zeventien die zich tegen betaling beschikbaar stelt. -/
@[artikel "248b"]
def art248b : Strafbepaling := strafbaar sr!"248b" 0 (gevangenisOfBoete (jaar 4) .vierde)
/-- Art. 248c: opzettelijk aanwezig zijn bij ontuchtige handelingen door een minderjarige, of bij de vertoning daarvan. -/
@[artikel "248c"]
def art248c : Strafbepaling := strafbaar sr!"248c" 0 (gevangenisOfBoete (jaar 4) .vierde)
/-- Art. 248d: iemand onder de zestien ertoe bewegen getuige te zijn van seksuele handelingen. -/
@[artikel "248d"]
def art248d : Strafbepaling := strafbaar sr!"248d" 0 (gevangenisOfBoete (jaar 2) .vierde)
/-- Art. 248e: langs elektronische weg een ontmoeting met iemand onder de zestien voorstellen. -/
@[artikel "248e"]
def art248e : Strafbepaling := strafbaar sr!"248e" 0 (gevangenisOfBoete (jaar 2) .vierde)
/-- Art. 248f: ontucht van een minderjarige met een derde door dwang teweegbrengen. -/
@[artikel "248f"]
def art248f : Strafbepaling := strafbaar sr!"248f" 0 (gevangenisOfBoete (jaar 10) .vijfde)

/-- Met wie de dader te maken heeft: iemand van een bepaalde leeftijd, of iemand die zich zo voordoet, ook als virtuele
creatie. -/
@[artikel "248a", artikel "248e"]
structure Doelpersoon where
  leeftijd : Nat
  /-- De leeftijd waarvoor iemand zich voordoet. -/
  voorgewendeLeeftijd : Option Nat := none
  deriving DecidableEq, Repr

/-- Jonger dan de grens, echt of voorgewend. -/
@[artikel "248a", artikel "248e"]
def Doelpersoon.onder (d : Doelpersoon) (grens : Nat) : Bool :=
  decide (d.leeftijd < grens) || d.voorgewendeLeeftijd.any (decide <| · < grens)

/-- Art. 248a: de middelen zijn giften of beloften van geld of goed, misbruik van feitelijk overwicht, of misleiding. -/
@[artikel "248a"]
def art248a_vervuld (middel opzettelijkBewogenTotOntucht : Bool) (d : Doelpersoon) : Bool :=
  middel && opzettelijkBewogenTotOntucht && d.onder 18

/-- Art. 248b: de leeftijdsgrens geldt zonder dat de dader haar hoeft te kennen. -/
@[artikel "248b"]
def art248b_vervuld (ontucht tegenBetalingBeschikbaar : Bool) (leeftijd : Nat) : Bool :=
  ontucht && tegenBetalingBeschikbaar && decide (16 ≤ leeftijd) && decide (leeftijd < 18)

/-- Art. 248c: de dader weet of moet vermoeden dat de ander minderjarig is. -/
@[artikel "248c"]
def art248c_vervuld (opzettelijkAanwezig vertoningInDaarvoorBestemdeGelegenheid bijHandelingen weetOfMoetVermoeden : Bool)
    (leeftijd : Nat) : Bool :=
  opzettelijkAanwezig && (bijHandelingen || vertoningInDaarvoorBestemdeGelegenheid) && weetOfMoetVermoeden && decide (leeftijd < 18)

/-- Art. 248d: de bestanddelen. -/
@[artikel "248d"]
def art248d_vervuld (bewogenGetuigeTeZijn ontuchtigOogmerk weetOfMoetVermoeden : Bool) (leeftijd : Nat) : Bool :=
  bewogenGetuigeTeZijn && ontuchtigOogmerk && weetOfMoetVermoeden && decide (leeftijd < 16)

/-- Art. 248e: het voorstel alleen is niet genoeg; de dader moet iets doen om de ontmoeting te verwezenlijken. -/
@[artikel "248e"]
def art248e_vervuld (elektronischeWeg ontmoetingVoorgesteld oogmerkOntuchtOfAfbeelding handelingTotVerwezenlijking : Bool)
    (d : Doelpersoon) : Bool :=
  elektronischeWeg && ontmoetingVoorgesteld && oogmerkOntuchtOfAfbeelding && handelingTotVerwezenlijking && d.onder 16

/-- Art. 248f: de bestanddelen. -/
@[artikel "248f"]
def art248f_vervuld (dwangGeweldOfDreiging opzettelijkBevorderd metDerde weetOfMoetVermoeden : Bool) (leeftijd : Nat) : Bool :=
  dwangGeweldOfDreiging && opzettelijkBevorderd && metDerde && weetOfMoetVermoeden && decide (leeftijd < 18)

/-- De verhouding tussen dader en slachtoffer (art. 248 lid 2, 249 en 250). -/
@[artikel "248" 2, artikel "249" 1, artikel "249" 2]
inductive Afhankelijkheid where
  | geen
  /-- Eigen kind. -/
  | eigenKind
  /-- Stief- of pleegkind (art. 249 en 250), of een kind onder zijn gezag of door hem in het gezin verzorgd (art. 248). -/
  | stiefOfPleegkind
  /-- Pupil, toevertrouwde minderjarige, of minderjarige bediende of ondergeschikte. -/
  | toevertrouwdOfOndergeschikt
  /-- Art. 249 lid 2 onder 1°: aan het gezag of de waakzaamheid van een ambtenaar toevertrouwd. Lid 3: ook van een in
  Nederland toegelaten functionaris van een vreemde staat. -/
  | onderAmbtenaar (vreemdeStaat : Bool)
  /-- Onder 2°: opgenomen in een gevangenis, inrichting, ziekenhuis of dergelijke instelling. -/
  | opgenomene
  /-- Onder 3°: patiënt of cliënt. -/
  | patientOfClient
  deriving DecidableEq, Repr

/-- Art. 249 lid 1: ontucht met een afhankelijke minderjarige. -/
@[artikel "249" 1]
def art249_lid1 : Strafbepaling := strafbaar sr!"249" 1 (gevangenisOfBoete (jaar 6) .vierde)
/-- Art. 249 lid 2: ontucht in ambt, instelling of zorg. -/
@[artikel "249" 2]
def art249_lid2 : Strafbepaling := strafbaar sr!"249" 2 art249_lid1.straf

/-- Art. 249: welk lid geldt? Lid 1 eist minderjarigheid, lid 2 niet. -/
@[artikel "249" 1, artikel "249" 2, artikel "249" 3]
def art249_toepasselijk (ontucht minderjarig : Bool) : Afhankelijkheid → Option Strafbepaling
  | .geen => none
  | .eigenKind | .stiefOfPleegkind | .toevertrouwdOfOndergeschikt => art249_lid1.als (ontucht && minderjarig)
  | .onderAmbtenaar _ | .opgenomene | .patientOfClient => art249_lid2.als ontucht

/-- Art. 250 lid 1 onder 1°: ontucht van een afhankelijke minderjarige met een derde bevorderen. -/
@[artikel "250" 1]
def art250_onder1 : Strafbepaling := strafbaar sr!"250" 1 (gevangenisOfBoete (jaar 4) .vierde) 1
/-- Art. 250 lid 1 onder 2°: ontucht van een andere minderjarige met een derde bevorderen. -/
@[artikel "250" 1]
def art250_onder2 : Strafbepaling := strafbaar sr!"250" 1 (gevangenisOfBoete (jaar 3) .vierde) 2

/-- Art. 250: welk onderdeel geldt, met een derde erbij voor een gewoonte (lid 2)? -/
@[artikel "250" 1, artikel "250" 2]
def art250_toepasselijk (opzettelijkBevorderd afhankelijk kentOfMoetVermoeden gewoonte : Bool) (leeftijd : Nat) :
    Option Strafbepaling :=
  ((if afhankelijk then art250_onder1 else art250_onder2).derdeHogerAls gewoonte).als
    (opzettelijkBevorderd && decide (leeftijd < 18) && (afhankelijk || kentOfMoetVermoeden))

/-! ## Art. 248: strafverzwaring -/

/-- De omstandigheden van art. 248. -/
@[artikel "248"]
structure Zedenverzwaring where
  /-- Lid 1. -/
  personen : Nat := 1
  /-- Lid 2: het slachtoffer is zijn kind, een kind onder zijn gezag of in zijn gezin, pupil, toevertrouwde minderjarige, of
  minderjarige bediende of ondergeschikte. -/
  afhankelijkeMinderjarige : Bool := false
  /-- Lid 3 en 4: misbruik van een kwetsbare positie. -/
  kwetsbarePositie : Bool := false
  /-- Lid 5 en 6: voorafgegaan, vergezeld of gevolgd van geweld. -/
  geweld : Bool := false
  leeftijd : Nat
  /-- Lid 7: zwaar letsel als gevolg, of levensgevaar te duchten. -/
  zwaarLetselOfLevensgevaar : Bool := false
  /-- Lid 8. -/
  dood : Bool := false
  deriving DecidableEq, Repr

/-- Art. 248 lid 1 tot en met 6: is er een grond om de straf met een derde te verhogen? -/
@[artikel "248" 1, artikel "248" 2, artikel "248" 3, artikel "248" 4, artikel "248" 5, artikel "248" 6]
def Zedenverzwaring.derde (v : Zedenverzwaring) (p : Wetsplaats) : Bool :=
  let a := p.artikel
  let onder18 := decide (v.leeftijd < 18)
  let lid1Van249 := a == sr!"249" && p.lid == 1
  let lid2Van249 := a == sr!"249" && p.lid == 2
  (decide (2 ≤ v.personen) && srs!"240b, 242 t/m 247, 248a t/m 248f, 249, 250".bevat a) ||
  (v.afhankelijkeMinderjarige && srs!"240b, 242 t/m 247, 248a t/m 248f".bevat a) ||
  (v.kwetsbarePositie && (srs!"240b, 244, 245, 248a t/m 248f, 250".bevat a || lid1Van249 ||
    (a == sr!"247" && decide (v.leeftijd < 16)))) ||
  (v.kwetsbarePositie && onder18 && (srs!"242, 246".bevat a || lid2Van249)) ||
  (v.geweld && (srs!"240b, 244, 245, 248a t/m 248f, 250".bevat a || lid1Van249)) ||
  (v.geweld && onder18 && (srs!"242, 243, 246, 247".bevat a || lid2Van249))

/-- Art. 248: de straf na verzwaring. Bij dood achttien jaar (lid 8), bij zwaar letsel of levensgevaar vijftien (lid 7), en
anders een derde erbij. Interpretatiekeuze: meer gronden tegelijk geven één keer een derde, want elk lid verhoogt "de in de
artikelen … bepaalde" straf; de andere lezing stapelt ze. -/
@[artikel "248" 7, artikel "248" 8]
def Zedenverzwaring.toepassen (v : Zedenverzwaring) (b : Strafbepaling) : Strafbepaling :=
  if v.dood && srs!"240b, 242, 243 t/m 247, 248a, 248b, 248f, 249".bevat b.plaats.artikel then
    strafbaar sr!"248" 8 (gevangenisOfBoete (jaar 18) .vijfde)
  else if v.zwaarLetselOfLevensgevaar && srs!"240b, 243, 245 t/m 247, 248a, 248b, 248f, 249".bevat b.plaats.artikel then
    strafbaar sr!"248" 7 (gevangenisOfBoete (jaar 15) .vijfde)
  else b.derdeHogerAls (v.derde b.plaats)

/-- **Bij zwaar letsel is verkrachting lichter bedreigd dan aanranding.** Art. 248 lid 7 noemt art. 242 en 244 niet. Daarop
blijft twaalf jaar staan, terwijl aanranding (art. 246) en ontucht (art. 247) met zwaar letsel vijftien jaar opleveren. De
officier kan het verschil alleen via samenloop met zware mishandeling (art. 302) herstellen. -/
theorem art248_lid7_zonder242 :
    let v : Zedenverzwaring := { leeftijd := 30, zwaarLetselOfLevensgevaar := true }
    (v.toepassen art242).gevangenis = jaar 12 ∧ (v.toepassen art244).gevangenis = jaar 12 ∧
    (v.toepassen art246).gevangenis = jaar 15 ∧ (v.toepassen art247).gevangenis = jaar 15 := by decide

/-- **Een pooier van minderjarigen kent geen verzwaring bij dood of letsel.** Art. 248 lid 7 en 8 noemen art. 248f wel, maar
art. 250 en 248c–248e niet. -/
theorem art248_lid8_zonder250 (l : Nat) :
    let v : Zedenverzwaring := { leeftijd := l, dood := true, zwaarLetselOfLevensgevaar := true }
    [art250_onder1, art250_onder2, art248c, art248d, art248e].all (fun b => v.toepassen b == b) = true := by
  simp [Zedenverzwaring.toepassen, Zedenverzwaring.derde, Strafbepaling.derdeHogerAls,
    show srs!"240b, 242, 243 t/m 247, 248a, 248b, 248f, 249".bevat art250_onder1.plaats.artikel = false by decide,
    show srs!"240b, 242, 243 t/m 247, 248a, 248b, 248f, 249".bevat art250_onder2.plaats.artikel = false by decide,
    show srs!"240b, 242, 243 t/m 247, 248a, 248b, 248f, 249".bevat art248c.plaats.artikel = false by decide,
    show srs!"240b, 242, 243 t/m 247, 248a, 248b, 248f, 249".bevat art248d.plaats.artikel = false by decide,
    show srs!"240b, 242, 243 t/m 247, 248a, 248b, 248f, 249".bevat art248e.plaats.artikel = false by decide,
    show srs!"240b, 243, 245 t/m 247, 248a, 248b, 248f, 249".bevat art250_onder1.plaats.artikel = false by decide,
    show srs!"240b, 243, 245 t/m 247, 248a, 248b, 248f, 249".bevat art250_onder2.plaats.artikel = false by decide,
    show srs!"240b, 243, 245 t/m 247, 248a, 248b, 248f, 249".bevat art248c.plaats.artikel = false by decide,
    show srs!"240b, 243, 245 t/m 247, 248a, 248b, 248f, 249".bevat art248d.plaats.artikel = false by decide,
    show srs!"240b, 243, 245 t/m 247, 248a, 248b, 248f, 249".bevat art248e.plaats.artikel = false by decide]

/-- **Geweld verzwaart de straf op verkrachting alleen bij minderjarigen.** Voor een meerderjarige zit het geweld al in
art. 242 (lid 6). -/
theorem art248_lid6_leeftijd :
    (({ leeftijd := 17, geweld := true } : Zedenverzwaring).toepassen art242).gevangenis = jaar 16 ∧
    (({ leeftijd := 18, geweld := true } : Zedenverzwaring).toepassen art242).gevangenis = jaar 12 := by decide

/-- Art. 251: de bijkomende straffen. Art. 240b–247 en 248a–250; voor een functionaris van een vreemde staat (art. 249 lid 2
onder 1° met lid 3) niet. -/
@[artikel "251" 1, artikel "251" 2, artikel "251" 3]
def art251_bijkomend (a : Artikelnr) (inBeroepBegaan doorVreemdeFunctionaris : Bool) : Bijkomend :=
  if srs!"240b t/m 247, 248a t/m 250".bevat a && !doorVreemdeFunctionaris then
    { rechten := rechten1_2_4, beroep := inBeroepBegaan }
  else {}

/-! ## Art. 252–254a: dronkenschap, kinderarbeid en dieren -/

/-- Art. 252 lid 1: drank geven aan een dronkaard, een minderjarige dronken maken, of iemand tot drank dwingen. -/
@[artikel "252" 1]
def art252_lid1 : Strafbepaling := strafbaar sr!"252" 1 (gevangenisOfBoete (maand 9) .derde)
/-- Art. 252 lid 2: zwaar letsel als gevolg. -/
@[artikel "252" 2]
def art252_lid2 : Strafbepaling := strafbaar sr!"252" 2 (gevangenisOfBoete (jaar 6) .vierde)
/-- Art. 252 lid 3: de dood als gevolg. -/
@[artikel "252" 3]
def art252_lid3 : Strafbepaling := strafbaar sr!"252" 3 (gevangenisOfBoete (jaar 9) .vijfde)

/-- Art. 252 lid 1: de drie gedragingen. -/
@[artikel "252" 1]
inductive Drankfeit where
  /-- 1°: bedwelmende drank verkopen of toedienen aan wie kennelijk dronken is. -/
  | aanDronkaard
  /-- 2°: iemand onder de achttien dronken maken. -/
  | dronkenMaken (leeftijd : Nat)
  /-- 3°: iemand met geweld of bedreiging tot drank dwingen. -/
  | dwingen (geweldOfBedreiging : Bool)
  deriving DecidableEq, Repr

/-- Art. 252: welk lid geldt? -/
@[artikel "252" 1, artikel "252" 2, artikel "252" 3]
def Drankfeit.toepasselijk (f : Drankfeit) (gevolg : Letselgevolg) : Option Strafbepaling :=
  (match gevolg with | .dood => art252_lid3 | .zwaarLetsel => art252_lid2 | _ => art252_lid1).als
    (match f with | .aanDronkaard => true | .dronkenMaken l => decide (l < 18) | .dwingen g => g)

/-- Art. 252 lid 4: beroepsontzetting. -/
@[artikel "252" 4]
def art252_bijkomend (inBeroepBegaan : Bool) : Bijkomend := { beroep := inBeroepBegaan }

/-- Art. 253: een kind onder de twaalf afstaan voor bedelarij of gevaarlijk werk. -/
@[artikel "253"]
def art253 : Strafbepaling := strafbaar sr!"253" 0 (gevangenisOfBoete (jaar 3) .vierde)
/-- Art. 253: de bestanddelen. -/
@[artikel "253"]
def art253_vervuld (onderWettigGezag afgestaan weetVanGebruik : Bool) (leeftijd : Nat) : Bool :=
  onderWettigGezag && afgestaan && weetVanGebruik && decide (leeftijd < 12)

/-- **Vanaf twaalf jaar mag een ouder zijn kind voor gevaarlijk werk afstaan, voor zover het dit artikel betreft.** De overige
zedenbepalingen beschermen tot zestien of achttien jaar. Uitbuiting blijft strafbaar als mensenhandel (art. 273f). -/
theorem art253_leeftijd : art253_vervuld true true true 12 = false ∧ art253_vervuld true true true 11 = true := by decide

/-- Art. 254: ontuchtige handelingen met een dier. -/
@[artikel "254"]
def art254 : Strafbepaling := strafbaar sr!"254" 0 (gevangenisOfBoete (jaar 1 + maand 6) .vierde)
/-- Art. 254a lid 1: een afbeelding daarvan maken, verspreiden of bezitten. -/
@[artikel "254a" 1]
def art254a_lid1 : Strafbepaling := strafbaar sr!"254a" 1 (gevangenisOfBoete (maand 6) .derde)
/-- Art. 254a lid 2: daarvan een beroep of gewoonte maken. -/
@[artikel "254a" 2]
def art254a_lid2 : Strafbepaling := strafbaar sr!"254a" 2 (gevangenisOfBoete (jaar 1) .vierde)
/-- Art. 254 en 254a: welke bepaling geldt? -/
@[artikel "254", artikel "254a" 1, artikel "254a" 2]
def art254_toepasselijk (handeling afbeelding beroepOfGewoonte : Bool) : Option Strafbepaling :=
  art254.als handeling <|> (if beroepOfGewoonte then art254a_lid2 else art254a_lid1).als afbeelding

/-! ## Titel XIV als geheel -/

/-- De strafbepalingen van titel XIV. -/
def titelXIV_bepalingen : List Strafbepaling :=
  [art239, art240, art240a, art240b_lid1, art240b_lid2, art240c, art242, art243, art244, art245, art246, art247, art248a,
   art248b, art248c, art248d, art248e, art248f, art249_lid1, art249_lid2, art250_onder1, art250_onder2, art252_lid1,
   art252_lid2, art252_lid3, art253, art254, art254a_lid1, art254a_lid2]

/-- Een `Boek2Artikel` als artikelnummer. -/
def Boek2Artikel.nr (a : Boek2Artikel) : Artikelnr := ⟨a.nummer, (a.letter.map fun c => 30 * (c.toNat - 'a'.toNat + 1)).getD 0⟩

/-- De lijst `titelXIV`, waarmee de APV zedendelicten herkent, bevat precies de artikelen met een strafbepaling. -/
theorem titelXIV_volledig :
    titelXIV_bepalingen.all (fun b => (titelXIV.map Boek2Artikel.nr).contains b.plaats.artikel) = true ∧
    titelXIV.all (fun a => (titelXIV_bepalingen.map (·.plaats.artikel)).contains a.nr) = true := by decide

/-- **Welke zedenmisdrijven tegen een minderjarige verjaren niet?** Alleen art. 240b lid 2 en art. 242 tot en met 246, omdat er
twaalf jaar op staat of art. 70 ze noemt. Ontucht met een kind onder de zestien (art. 247) en met een afhankelijke
minderjarige (art. 249) verjaren wel, na twaalf jaar. De termijn begint pas als het slachtoffer achttien wordt (art. 71). -/
theorem zeden_verjaring :
    (titelXIV_bepalingen.filter fun b => b.verjaring true == none) = [art240b_lid2, art242, art243, art244, art245, art246] ∧
    art247.verjaring true = some 12 ∧ art249_lid1.verjaring true = some 12 := by decide

end Wetgeving.WetboekVanStrafrecht
