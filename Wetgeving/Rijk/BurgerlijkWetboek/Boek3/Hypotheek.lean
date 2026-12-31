import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.OpenbareRegisters
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Pand
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vernietiging

/-!
# Burgerlijk Wetboek Boek 3, titel 9, afdeling 4: hypotheek (art. 3:260–3:275)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

`Hypotheekrecht.gaatVoor` bepaalt de rang uit de inschrijving (art. 3:21), de voorrang van de verkoper (art. 3:261) en rangwisseling (art. 3:262). `executie` verdeelt de opbrengst: kosten, hypotheken op volgorde tot hun maximum, de huurder wiens recht vervalt (art. 3:264 lid 7), en het overschot voor de eigenaar. Bedragen in centen.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (maandenLater)

/-! ## Vestiging (art. 3:260 en 3:263) -/

/-- De hypotheekakte (art. 3:260 lid 1 en 3). -/
@[artikel "3:260" 1, artikel "3:260" 3, artikel "3:260" 4]
structure Hypotheekakte where
  goed : Goed
  notarieelTussenPartijen : Bool := true
  /-- Een aanduiding van de vordering of van de feiten waaruit die blijkt. -/
  vorderingAangeduid : Bool := true
  /-- Het bedrag, of het maximum als het bedrag nog niet vaststaat. -/
  bedragOfMaximum : Option Nat
  /-- De hypotheekhouder koos woonplaats in Nederland. -/
  woonplaatsGekozen : Bool := true
  /-- Lid 3: trad voor de hypotheekgever een gevolmachtigde op, dan was die volmacht authentiek verleend. -/
  volmachtAuthentiek : Option Bool := none
  ingeschreven : Bool := true
  deriving DecidableEq, Repr

/-- Art. 3:260 lid 1 en 3: is de hypotheek gevestigd? Leeskeuze: elk vereiste dat "moet", telt voor de geldigheid mee. Andere lezing: de woonplaatskeuze is een ordevoorschrift zonder nietigheid. -/
@[artikel "3:260" 1, artikel "3:260" 3, artikel "3:260" 4]
def Hypotheekakte.gevestigd (h : Hypotheekakte) : Bool :=
  h.goed.registergoed && h.notarieelTussenPartijen && h.vorderingAangeduid && h.bedragOfMaximum.isSome && h.woonplaatsGekozen && h.volmachtAuthentiek.getD true && h.ingeschreven

/-- **Zonder bedrag of maximum geen hypotheek.** Latere schuldeisers moeten in het register kunnen zien wat er voorgaat. -/
theorem art3_260_bedrag (h : Hypotheekakte) (hb : h.bedragOfMaximum = none) : h.gevestigd = false := by simp [Hypotheekakte.gevestigd, hb]

/-- **Een volmacht voor een hypotheek moet langs de notaris, voor de verkoop van hetzelfde huis niet** (vergelijk art. 3:89 lid 3). -/
theorem art3_260_volmacht (h : Hypotheekakte) (hv : h.volmachtAuthentiek = some false) : h.gevestigd = false ∧ art3_89_akteVoldoet true true true = true := by simp [Hypotheekakte.gevestigd, hv, art3_89_akteVoldoet]

/-- Art. 3:260 lid 2: de schuldenaar betaalt de kosten, tenzij anders is bedongen. -/
@[artikel "3:260" 2]
def art3_260_kostenSchuldenaar (andersBedongen : Bool) : Bool := !andersBedongen

/-- Art. 3:263 lid 2: een beding voor meer dan drie jaar rente zonder maximumbedrag is nietig. -/
@[artikel "3:263" 2]
def art3_263_rentebeding (jaren : Nat) (maximumVermeld : Bool) : Geldigheid := if decide (3 < jaren) && !maximumVermeld then .nietig else .geldig

/-- Wat de hypotheekakte over rente bepaalt (art. 3:263). -/
@[artikel "3:263" 1, artikel "3:263" 2]
structure Rentebepaling where
  /-- Over hoeveel jaar de hypotheek rente dekt; nul: geen. -/
  jaren : Nat
  /-- Ook rente krachtens overeenkomst, en niet alleen die krachtens de wet. -/
  ookOvereengekomen : Bool := true
  maximumbedrag : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 3:263: voor hoeveel dekt een hypotheek deze vordering? Naast de hoofdsom drie jaar rente "krachtens de wet"; rente krachtens overeenkomst alleen als de akte dat bepaalt, anders dan bij pand (`art3_244_dekking`). Een beding over meer dan drie jaar zonder maximumbedrag is nietig (lid 2). Leeskeuze: dan geldt lid 1, alsof er niets was bepaald.
Andere lezing: het beding blijft voor drie jaar staan. Beide leden gaan over bepaalde vorderingen; dekt de hypotheek alles wat de schuldenaar schuldig wordt, dan beslist de akte. -/
@[artikel "3:263" 1, artikel "3:263" 2]
def art3_263_dekking (hoofdsom : Nat) (r : Zekerheidsrente) (bepaaldeVordering : Bool := true) (akte : Option Rentebepaling := none) : Nat :=
  hoofdsom + match akte.filter fun a => !bepaaldeVordering || art3_263_rentebeding a.jaren a.maximumbedrag.isSome == .geldig with
    | none => if bepaaldeVordering then r.wettelijk * min r.jaren 3 else 0
    | some a => let rente := (r.wettelijk + if a.ookOvereengekomen then r.overeengekomen else 0) * min r.jaren a.jaren; a.maximumbedrag.elim rente (min rente)

/-- **De afgesproken rente over een lening is met pand vanzelf gedekt, met hypotheek alleen als de akte het zegt** (art. 3:244 tegenover 3:263 lid 1). Wettelijke rente is bij allebei drie jaar gedekt. -/
theorem art3_263_tegenoverPand (h o w : Nat) : let r : Zekerheidsrente := { overeengekomen := o, jaren := 3 }; let wet : Zekerheidsrente := { wettelijk := w, jaren := 5 }
    art3_244_dekking h r = h + o * 3 ∧ art3_263_dekking h r = h ∧ art3_263_dekking h r true (some { jaren := 3 }) = h + o * 3 ∧ art3_263_dekking h wet = art3_244_dekking h wet ∧ art3_263_dekking h wet = h + w * 3 := by
  simp [art3_244_dekking, art3_263_dekking, art3_263_rentebeding, Option.filter]

/-- **Vijf jaar rente bedingen zonder maximumbedrag helpt de bank niet, met een maximumbedrag wel, tot dat bedrag** (art. 3:263 lid 2). Drie jaar mag zonder maximum. De akte kan de rente ook uitsluiten. Bij een hypotheek voor alles wat de klant schuldig wordt, geldt alleen de akte. -/
theorem art3_263_vijfJaar : let r : Zekerheidsrente := { overeengekomen := 10, wettelijk := 7, jaren := 5 }; let met (a : Rentebepaling) := art3_263_dekking 1000 r true (some a)
    art3_263_dekking 1000 r = 1021 ∧ met { jaren := 5 } = 1021 ∧ met { jaren := 4 } = 1021 ∧ met { jaren := 5, maximumbedrag := some 60 } = 1060 ∧ met { jaren := 5, maximumbedrag := some 100 } = 1085 ∧ met { jaren := 3 } = 1051 ∧ met { jaren := 3, ookOvereengekomen := false } = 1021 ∧ met { jaren := 0 } = 1000 ∧
    art3_263_dekking 1000 r false = 1000 ∧ art3_263_dekking 1000 r false (some { jaren := 5 }) = 1085 ∧ art3_263_rentebeding 3 false = .geldig ∧ art3_263_rentebeding 4 false = .nietig ∧ art3_263_rentebeding 4 true = .geldig := by decide

/-! ## Rang (art. 3:261 en 3:262) -/

/-- Een ingeschreven hypotheek. -/
@[artikel "3:261" 1, artikel "3:261" 2, artikel "3:262" 1]
structure Hypotheekrecht where
  houder : String
  /-- Wat er te vorderen is, met rente (`art3_263_dekking`) en kosten voor zover gedekt. -/
  vordering : Nat
  maximum : Nat
  inschrijving : Inschrijving
  /-- Art. 3:261: voor de onbetaalde koopprijs of een schuld uit verdeling, bedongen en in de leveringsakte vermeld, en tegelijk met die akte ingeschreven. -/
  voorKoopsomOfVerdeling : Bool := false
  deriving DecidableEq, Repr

/-- Rangwisseling (art. 3:262): een ingeschreven notariële akte met toestemming van wie achteruitgaat. Het geldt ook tussen een hypotheek en een ander beperkt recht (lid 2). -/
@[artikel "3:262" 1, artikel "3:262" 2]
structure Rangwisseling where
  /-- Wie voorgaat. -/
  hoger : String
  /-- Wie achteruitgaat. -/
  lager : String
  notarieelEnIngeschreven : Bool := true
  toestemmingLager : Bool := true
  deriving DecidableEq, Repr

@[artikel "3:262" 1]
def Rangwisseling.geldig (r : Rangwisseling) : Bool := r.notarieelEnIngeschreven && r.toestemmingLager

/-- Gaat `a` voor `b`? Eerst een geldige rangwisseling, dan bij gelijktijdige inschrijving de koopsomhypotheek, dan de gewone volgorde van art. 3:21. `none`: de wet beslist niet.
Leeskeuze: twee hypotheken van verschillende houders die allebei dezelfde rang zouden krijgen, zijn onverenigbaar in de zin van art. 3:21 lid 2. -/
@[artikel "3:261" 1, artikel "3:261" 2, artikel "3:262" 1]
def Hypotheekrecht.gaatVoor (a b : Hypotheekrecht) (wissels : List Rangwisseling := []) : Option Bool :=
  if wissels.any fun r => r.geldig && r.hoger == a.houder && r.lager == b.houder then some true
  else if wissels.any fun r => r.geldig && r.hoger == b.houder && r.lager == a.houder then some false
  else if a.inschrijving.tijdstip == b.inschrijving.tijdstip && a.voorKoopsomOfVerdeling != b.voorKoopsomOfVerdeling then some a.voorKoopsomOfVerdeling
  else a.inschrijving.gaatVoor b.inschrijving (onverenigbaar := true) (verschillendePersonen := a.houder != b.houder)

/-- **Wie het eerst inschrijft gaat voor**, ook als de andere akte ouder is. -/
theorem art3_21_eersteInschrijving (a b : Hypotheekrecht) (h : a.inschrijving.tijdstip < b.inschrijving.tijdstip) : a.gaatVoor b = some true := by
  have hne : a.inschrijving.tijdstip ≠ b.inschrijving.tijdstip := Nat.ne_of_lt h
  simp [Hypotheekrecht.gaatVoor, Inschrijving.gaatVoor, hne, h]

/-- **De verkoper die op zijn geld wacht, gaat voor de bank van de koper**, als hij tegelijk inschrijft, ook met een latere akte. -/
theorem art3_261_verkoper (v b : Hypotheekrecht) (h : v.inschrijving.tijdstip = b.inschrijving.tijdstip) (hv : v.voorKoopsomOfVerdeling = true) (hb : b.voorKoopsomOfVerdeling = false) : v.gaatVoor b = some true := by
  simp [Hypotheekrecht.gaatVoor, h, hv, hb]

/-- **Niemand zakt in rang zonder eigen toestemming.** -/
theorem art3_262_toestemming (r : Rangwisseling) (h : r.toestemmingLager = false) (a b : Hypotheekrecht) : a.gaatVoor b [r] = a.gaatVoor b := by simp [Hypotheekrecht.gaatVoor, Rangwisseling.geldig, h]

/-! ## Huurbeding en andere bedingen (art. 3:264–3:267a) -/

/-- Een verhuur in strijd met het huurbeding (art. 3:264). -/
@[artikel "3:264" 1, artikel "3:264" 2, artikel "3:264" 3, artikel "3:264" 4, artikel "3:264" 5]
structure Huurbeding where
  /-- Lid 1: uitdrukkelijk in de hypotheekakte. -/
  uitdrukkelijkInAkte : Bool := true
  /-- Lid 2: de executie is aangezegd of overgenomen (art. 544 Rv). -/
  aangezegd : Bool := true
  /-- Lid 3 en 4: het beding is in strijd met dwingend huur- of pachtrecht. -/
  strijdMetDwingendRecht : Bool := false
  /-- Lid 3: de grondkamer legde een andere inhoud op of vernietigde een wijziging die aan het beding voldeed. -/
  grondkamerAnders : Bool := false
  /-- Lid 4: al verhuurd bij de vestiging, en nu niet op ongewone, zwaardere voorwaarden. -/
  alVerhuurdBijVestiging : Bool := false
  /-- Lid 5: de huurder van woonruimte moet ontruimen. -/
  woonruimteOntruimen : Bool := false
  /-- Lid 5: de voorzieningenrechter gaf verlof. -/
  verlof : Bool := false
  /-- Lid 5: de huurder stemde schriftelijk in met vernietiging, of huurde na de bekendmaking van de executie. -/
  verlofNietNodig : Bool := false
  deriving DecidableEq, Repr

/-- Kan de hypotheekhouder (of, als hij dat in de voorwaarden overlaat, de koper) het beding tegen de huurder inroepen? -/
@[artikel "3:264" 1, artikel "3:264" 2, artikel "3:264" 3, artikel "3:264" 4, artikel "3:264" 5]
def Huurbeding.inroepbaar (h : Huurbeding) : Bool :=
  h.uitdrukkelijkInAkte && h.aangezegd && !h.strijdMetDwingendRecht && !h.grondkamerAnders && !h.alVerhuurdBijVestiging && (!h.woonruimteOntruimen || h.verlof || h.verlofNietNodig)

/-- **Een bewoner hoeft zonder verlof van de rechter niet weg**, tenzij hij schriftelijk instemde of pas na de aankondiging van de veiling huurde. -/
theorem art3_264_verlof (h : Huurbeding) (h1 : h.woonruimteOntruimen = true) (h2 : h.verlof = false) (h3 : h.verlofNietNodig = false) : h.inroepbaar = false := by simp [Huurbeding.inroepbaar, h1, h2, h3]

/-- **Wie er al woonde toen de bank de hypotheek nam, is veilig.** -/
theorem art3_264_zittendeHuurder (h : Huurbeding) (hz : h.alVerhuurdBijVestiging = true) : h.inroepbaar = false := by simp [Huurbeding.inroepbaar, hz]

/-- Waarom de hypotheekhouder bij een woning het beding níét hoeft in te roepen (art. 3:264 lid 1, tweede zin). -/
@[artikel "3:264" 1]
inductive GeenInroeping where
  /-- a: de huur helpt de opbrengst. -/
  | huurInBelangVanOpbrengst
  /-- b: ook met de huur worden alle hypotheekhouders met het beding voldaan. -/
  | voldoendeOpbrengst
  /-- c: bij de bekendmaking gebruikt niemand het goed als huurder. -/
  | geenHuurders
  deriving DecidableEq, Repr

/-- Bij een openbare verkoop van een woning moet hij het beding inroepen, tenzij een van de gronden zich voordoet. -/
@[artikel "3:264" 1]
def art3_264_moetInroepen (woningOpenbareVerkoop : Bool) (gegrondeRedenen : List GeenInroeping) : Bool := woningOpenbareVerkoop && gegrondeRedenen.isEmpty

/-- Art. 3:264 lid 2: de drie jaar van art. 3:52 lopen vanaf de aanzegging of overneming. De verhuur wordt alleen vernietigd voor wie het beding inroept en voor zover zijn recht dat vraagt. -/
@[artikel "3:264" 2]
def art3_264_laatsteDag (aanzegging : Dag) : Option Dag := (Vernietigingsgrond.andere (some aanzegging)).laatsteDag

/-- Art. 3:264 lid 3, laatste zin: een beding dat tot korter verpachten verplicht dan twaalf jaar voor een hoeve of zes jaar voor los land is nietig. -/
@[artikel "3:264" 3]
def art3_264_pachtbeding (hoeve : Bool) (jaren : Nat) : Geldigheid := if jaren < (if hoeve then 12 else 6) then .nietig else .geldig

/-- Art. 3:264 lid 6: het verlof wordt gegeven, tenzij ook met de huur kennelijk alle hypotheekhouders met zo'n beding worden voldaan. -/
@[artikel "3:264" 6]
def art3_264_verlofGeven (opbrengstMetHuur vorderingenMetBeding : Nat) : Bool := decide (opbrengstMetHuur < vorderingenMetBeding)

/-- Art. 3:264 lid 6: de rechter geeft de huurder tijd, hoogstens zes maanden na de betekening. -/
@[artikel "3:264" 6]
def art3_264_ontruimenVanaf (betekend bepaald : Dag) : Dag := min bepaald (maandenLater betekend 6)

theorem art3_264_zesMaanden (b d : Dag) : art3_264_ontruimenVanaf b d ≤ maandenLater b 6 := Nat.min_le_right _ _

/-- Art. 3:264 lid 8: ook de medehuurder van art. 7:266 of 7:267 is huurder. -/
@[artikel "3:264" 8]
def art3_264_huurder (huurder medehuurder : Bool) : Bool := huurder || medehuurder

/-- Art. 3:265: op een verbod om het goed te veranderen kan geen beroep worden gedaan als de kantonrechter de huurder, of de grondkamer de pachter of verpachter, machtigde. -/
@[artikel "3:265"]
def art3_265_veranderverbodGeldt (uitdrukkelijkInAkte gemachtigd : Bool) : Bool := uitdrukkelijkInAkte && !gemachtigd

/-- Art. 3:266: de hypotheekgever mag wat hij later aanbracht weghalen, tenzij het onderpand moest zijn; met herstel van de oude toestand en, als het gevraagd wordt, zekerheid zolang dat niet klaar is. -/
@[artikel "3:266"]
def art3_266_wegnemen (moestOnderpandZijn herstelt zekerheidGevraagd zekerheidGesteld : Bool) : Bool := !moestOnderpandZijn && herstelt && (!zekerheidGevraagd || zekerheidGesteld)

/-- Wat de hypotheekhouder zelf in handen wil nemen (art. 3:267 lid 1 en 2). -/
@[artikel "3:267" 1, artikel "3:267" 2]
inductive Inbezitname where
  /-- Lid 1: beheren, bij ernstig tekortschieten. -/
  | beheer (ernstigTekortgeschoten : Bool)
  /-- Lid 2: onder zich nemen, als dat voor de executie nodig is. -/
  | onderZichNemen (nodigVoorExecutie : Bool)
  deriving DecidableEq, Repr

/-- Art. 3:267 lid 1, 2 en 5: alleen met een uitdrukkelijk beding én machtiging van de voorzieningenrechter, die ook een notaris kan vragen (lid 6). -/
@[artikel "3:267" 1, artikel "3:267" 2, artikel "3:267" 5, artikel "3:267" 6]
def Inbezitname.toegestaan (i : Inbezitname) (bedongen machtiging : Bool) : Bool := bedongen && machtiging && match i with
  | .beheer b | .onderZichNemen b => b

/-- **Zonder beding in de akte krijgt de bank het beheer niet, hoe groot de achterstand ook is.** -/
theorem art3_267_beding (i : Inbezitname) (m : Bool) : i.toegestaan false m = false := by simp [Inbezitname.toegestaan]

/-- Art. 3:267 lid 3 en 4: de machtiging tot onder zich nemen brengt ontruiming mee, tegen iedereen in de zaak behalve de huurder van art. 3:264 lid 4 en 8. -/
@[artikel "3:267" 3, artikel "3:267" 4]
def art3_267_ontruimen (onderZichNemen huurder : Bool) : Bool := onderZichNemen && !huurder

/-- Art. 3:267a: bezichtiging en "te koop"-borden dulden vanaf de aanzegging van de executie, ook als gebruiker van een woning; bij weigering helpt art. 550 Rv. -/
@[artikel "3:267a" 1, artikel "3:267a" 2, artikel "3:267a" 3]
def art3_267a_dulden (hypotheekgeverOfGebruiker : Bool) (aangezegd : Option Dag) (op : Dag) : Bool := hypotheekgeverOfGebruiker && aangezegd.any (· ≤ op)

vereist WetboekVanBurgerlijkeRechtsvordering art "516" voor GeenInroeping omdat "art. 3:264 lid 1 onder c en lid 5: de bekendmaking van de executoriale verkoop"
vereist WetboekVanBurgerlijkeRechtsvordering art "544" voor art3_267a_dulden omdat "art. 3:264 lid 2 en 3:267a lid 2: de aanzegging van de executie"
vereist WetboekVanBurgerlijkeRechtsvordering art "550" voor art3_267a_dulden omdat "art. 3:267a lid 3: gedwongen bezichtiging"

/-! ## Verkoop (art. 3:268) -/

/-- Hoe de hypotheekhouder zijn geld wil halen. -/
@[artikel "3:268" 1, artikel "3:268" 2, artikel "3:268" 4, artikel "3:268" 5]
inductive Hypotheekverhaal where
  /-- Lid 1: openbaar, bij een bevoegde notaris. -/
  | openbaar (bijNotaris : Bool)
  /-- Lid 2: onderhands, met goedkeuring van de voorzieningenrechter. -/
  | onderhands (goedgekeurd : Bool)
  /-- Lid 5: anders, zoals toe-eigening of een afspraak vooraf. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 3:268 lid 1, 2, 4 en 5: mag het? Bij verzuim, volgens de regels van het Wetboek van Burgerlijke Rechtsvordering. -/
@[artikel "3:268" 1, artikel "3:268" 2, artikel "3:268" 4, artikel "3:268" 5]
def Hypotheekverhaal.toegestaan (h : Hypotheekverhaal) (verzuim formaliteitenGevolgd : Bool) : Bool := verzuim && formaliteitenGevolgd && match h with
  | .openbaar b | .onderhands b => b
  | .anders => false

/-- **Bij pand kunnen partijen na het verzuim zelf een andere verkoop afspreken, bij hypotheek komt er altijd een notaris of rechter aan te pas.** -/
theorem art3_268_tegenoverPand (v f : Bool) : (Pandverkoop.afgesproken true true).toegestaan = true ∧ Hypotheekverhaal.anders.toegestaan v f = false := by simp [Pandverkoop.toegestaan, Hypotheekverhaal.toegestaan]

/-- Art. 3:268 lid 2, tweede zin: kan de rechter een later bod volgen? Het moet gunstiger zijn en voor het einde van de behandeling komen, van iemand die belang heeft bij een hogere opbrengst. Uitkomst: het bod waarop kan worden verkocht. -/
@[artikel "3:268" 2]
def art3_268_bod (voorgelegd : Nat) (nieuw : Option Nat) (opTijdEnBelanghebbend : Bool) : Nat := if opTijdEnBelanghebbend then nieuw.elim voorgelegd (max voorgelegd) else voorgelegd

/-- **Een later bod kan de prijs alleen verhogen.** -/
theorem art3_268_hoger (v : Nat) (n : Option Nat) (b : Bool) : v ≤ art3_268_bod v n b := by
  cases b <;> cases n <;> simp [art3_268_bod]; omega

/-- Art. 3:268 lid 2 en 3: ontruimen kan pas na de inschrijving van de levering. Beroep is er niet. -/
@[artikel "3:268" 2, artikel "3:268" 3]
def art3_268_ontruimen (bepaald : Dag) (ingeschreven : Option Dag) (op : Dag) : Bool := ingeschreven.any fun i => decide (max bepaald i ≤ op)

vereist WetboekVanBurgerlijkeRechtsvordering art "548" voor art3_268_bod omdat "art. 3:268 lid 3: de termijn voor het verzoek tot onderhandse verkoop"

/-! ## De opbrengst (art. 3:270–3:273) -/

/-- De executie van een verhypothekeerd goed. -/
@[artikel "3:270" 1, artikel "3:270" 2, artikel "3:264" 7]
structure Executie where
  koopprijs : Nat
  kosten : Nat
  /-- De hypotheken, van de hoogste naar de laagste rang (zie `Hypotheekrecht.gaatVoor`). -/
  hypotheken : List Hypotheekrecht
  /-- Art. 3:264 lid 7 en 3:282: vergoeding voor een huurder, pachter of beperkt gerechtigde wiens recht vervalt. Leeskeuze: na alle hypotheken; dat klopt als alle hypotheekhouders het beding kunnen inroepen. -/
  vergoedingVervallenRecht : Nat := 0
  /-- Beslagleggers en andere schuldeisers. -/
  overigeSchuldeisers : List Nat := []
  deriving DecidableEq, Repr

/-- Wat een hypotheek hoogstens dekt: de vordering, tot het maximum in de akte (art. 3:260 lid 1). -/
@[artikel "3:260" 1]
def Hypotheekrecht.gedekt (h : Hypotheekrecht) : Nat := min h.vordering h.maximum

def Executie.netto (e : Executie) : Nat := e.koopprijs - e.kosten

def Executie.groepen (e : Executie) : List (List Nat) := e.hypotheken.map (fun h => [h.gedekt]) ++ [[e.vergoedingVervallenRecht], e.overigeSchuldeisers]

/-- Art. 3:270 lid 1, 2 en 5: wat ieder krijgt, en het overschot voor de eigenaar. -/
@[artikel "3:270" 1, artikel "3:270" 2, artikel "3:270" 5, artikel "3:264" 7]
def Executie.verdeling (e : Executie) : List (List Nat) × Nat :=
  let uit := verdeelOpbrengst e.netto e.groepen
  (uit, e.netto - (uit.map List.sum).sum)

/-- **Wat er is uitgekeerd en wat de eigenaar krijgt, is samen precies de netto-opbrengst.** Er blijft niets hangen. -/
theorem art3_270_sluit (e : Executie) : (e.verdeling.1.map List.sum).sum + e.verdeling.2 = e.netto := by
  have := art3_277_nietMeer e.netto e.groepen
  simp only [Executie.verdeling]; omega

/-- **Voor elke hypotheek geldt het maximum uit de akte**: is de schuld hoger, dan deelt de bank voor de rest niet met voorrang mee. -/
theorem art3_260_maximum (h : Hypotheekrecht) : h.gedekt ≤ h.maximum := Nat.min_le_right _ _

/-- Een huis van 300.000 met 10.000 kosten. De eerste bank heeft 250.000 te vorderen, de tweede 60.000 met een maximum van 50.000: de tweede krijgt 40.000 en de eigenaar niets. -/
theorem art3_270_voorbeeld : Executie.verdeling { koopprijs := 300000, kosten := 10000, hypotheken := [⟨"eerste", 250000, 260000, ⟨1, 1, true, none⟩, false⟩, ⟨"tweede", 60000, 50000, ⟨2, 2, true, none⟩, false⟩] } = ([[250000], [40000], [0], []], 0) := by decide

/-- Wat de notaris met de netto-opbrengst doet (art. 3:270 lid 2–5). -/
@[artikel "3:270" 2, artikel "3:270" 3, artikel "3:270" 4, artikel "3:270" 5]
inductive Notarishandeling where
  /-- Lid 2 en 5: rechtstreeks uitkeren. -/
  | uitkeren
  /-- Lid 3: alleen wat de eerste hypotheekhouder toekomt uitkeren, op grond van zijn goedgekeurde verklaring; de rest storten. -/
  | eersteUitkerenRestStorten
  /-- Lid 3: storten bij een bewaarder. -/
  | storten
  /-- Lid 4: wachten op de voorzieningenrechter. -/
  | opschorten
  deriving DecidableEq, Repr

/-- Art. 3:270 lid 2–5. Van deze regels kan in de verkoopvoorwaarden niet worden afgeweken (lid 7); schiet de notaris tekort, dan is ook de Staat aansprakelijk (lid 6). `anderen`: andere hypotheekhouders, beslagleggers of gerechtigden wier recht vervalt. -/
@[artikel "3:270" 2, artikel "3:270" 3, artikel "3:270" 4, artikel "3:270" 5, artikel "3:270" 6, artikel "3:270" 7]
def notarisMoet (anderen allenEens eersteMetGoedgekeurdeVerklaring ernstigVermoedenOnjuist : Bool) : Notarishandeling :=
  if anderen && allenEens then .uitkeren
  else if anderen && !eersteMetGoedgekeurdeVerklaring then .storten
  else if ernstigVermoedenOnjuist then .opschorten
  else if anderen then .eersteUitkerenRestStorten else .uitkeren

/-- **Een tweede hypotheekhouder die dwarsligt, houdt het geld van de eerste bank niet tegen**, als haar verklaring is goedgekeurd. -/
theorem art3_270_dwarsligger : notarisMoet true false true false = .eersteUitkerenRestStorten := rfl

vereist WetboekVanBurgerlijkeRechtsvordering art "445" voor Notarishandeling omdat "art. 3:270 lid 3: de eisen aan de bewaarder"
vereist WetboekVanBurgerlijkeRechtsvordering art "551" voor Executie omdat "art. 3:271 lid 1: de gerechtelijke rangregeling"

/-- Art. 3:271: worden de belanghebbenden het niet eens, dan kan ieder na de betaling een rangregeling vragen. Komen zij er alsnog uit, dan betaalt de bewaarder op vertoon van een authentieke akte. -/
@[artikel "3:271" 1, artikel "3:271" 2]
def art3_271_bewaarderKeertUit (rangregelingGesloten overeenstemmingInAuthentiekeAkte : Bool) : Bool := rangregelingGesloten || overeenstemmingInAuthentiekeAkte

/-- Art. 3:272: rekening en verantwoording. De verkoper die betaald is, legt haar af binnen een maand na de betaling (lid 1); wie in de rangregeling zat, kan haar vragen binnen een maand na de sluiting (lid 2). De laatste dag. -/
@[artikel "3:272" 1, artikel "3:272" 2]
def art3_272_laatsteDag (betalingOfSluiting : Dag) : Option Dag := AlgemeneTermijnenwet.einddag betalingOfSluiting (.maanden 1)

/-- Een recht op het verkochte goed (art. 3:273 lid 1). -/
@[artikel "3:273" 1]
inductive RechtOpVerkocht where
  | hypotheek
  | beslag
  /-- `inroepbaarTegenVerkoper`: ouder dan de hypotheek van de verkoper, zodat hij het moet dulden. -/
  | anderBeperktRecht (inroepbaarTegenVerkoper : Bool)
  deriving DecidableEq, Repr

/-- Art. 3:273 lid 1: vervalt het door levering én betaling? Alle hypotheken vervallen, ook die van een hogere rang dan de verkoper. -/
@[artikel "3:273" 1]
def RechtOpVerkocht.vervalt : RechtOpVerkocht → Bool
  | .hypotheek | .beslag => true
  | .anderBeperktRecht b => !b

/-- **De koper van een geveild huis krijgt het vrij van alle hypotheken, maar niet vrij van een ouder recht van overpad.** Bij pand is dat anders: daar blijven hogere pandrechten rusten (art. 3:248 lid 3). -/
theorem art3_273_zuivering : RechtOpVerkocht.hypotheek.vervalt = true ∧ (RechtOpVerkocht.anderBeperktRecht true).vervalt = false ∧ art3_248_blijftRusten 0 1 = true := by decide

/-- Art. 3:273 lid 2 en 3: de verklaring van de voorzieningenrechter, op bewijs van een regelmatige verkoop en betaling; ingeschreven machtigt zij de bewaarder tot doorhaling. -/
@[artikel "3:273" 2, artikel "3:273" 3]
def art3_273_doorhaling (verkoopRegelmatig prijsGestort verklaringIngeschreven : Bool) : Bool := verkoopRegelmatig && prijsGestort && verklaringIngeschreven

/-! ## Doorhalen na aflossing (art. 3:274 en 3:275) -/

/-- Een verklaring dat de hypotheek is vervallen (art. 3:274 lid 1 en 2). -/
@[artikel "3:274" 1, artikel "3:274" 2]
structure Vervallenverklaring where
  /-- Bij authentieke akte. -/
  authentiek : Bool
  ingeschreven : Bool
  deriving DecidableEq, Repr

/-- Hoe de bewaarder tot doorhaling wordt gemachtigd (art. 3:274). -/
@[artikel "3:274" 1, artikel "3:274" 2, artikel "3:274" 3, artikel "3:274" 4]
inductive Royement where
  /-- Lid 1 en 2: de verklaring van de schuldeiser; `beperktGerechtigde`: ook die van wie een beperkt recht op de vordering heeft, als die er is. -/
  | schuldeiser (verklaring : Vervallenverklaring) (beperktGerechtigde : Option Vervallenverklaring)
  /-- Lid 3: geweigerd; dan een vonnis van de rechtbank, volgens art. 3:29. -/
  | doorRechter (inKrachtVanGewijsde ingeschreven : Bool)
  /-- Lid 4: vermenging: verklaring van de eigenaar zelf, als er geen beperkt recht op de vordering rust. -/
  | vermenging (authentiek beperktRechtOpVordering : Bool)
  deriving DecidableEq, Repr

/-- Art. 3:274: is de bewaarder gemachtigd? De verklaringen van lid 1 machtigen "dan tezamen", dus als zij allemaal zijn ingeschreven (lid 2). Bij een vonnis (lid 3) geldt art. 3:29 lid 4: in kracht van gewijsde en ingeschreven. -/
@[artikel "3:274" 1, artikel "3:274" 2, artikel "3:274" 3, artikel "3:274" 4]
def Royement.machtigt : Royement → Bool
  | .schuldeiser v b => v.authentiek && v.ingeschreven && b.all fun w => w.authentiek && w.ingeschreven
  | .doorRechter gewijsde ingeschreven => (Waardeloosheid.vonnis gewijsde ingeschreven).doorhalen true
  | .vermenging a b => a && !b

/-- **Aflossen haalt de hypotheek niet uit het register**: daarvoor is nog een verklaring bij de notaris nodig, op kosten van de eigenaar. De hypotheek zelf is met de schuld al weg (art. 3:7). -/
theorem art3_274_aflossen (i : Bool) (b : Option Vervallenverklaring) : (Royement.schuldeiser ⟨false, i⟩ b).machtigt = false := by simp [Royement.machtigt]

/-- **Een akte van de bank in de la haalt de hypotheek niet weg**: zij moet zijn ingeschreven. Rust er een pandrecht op de vordering, dan moet ook de verklaring van de pandhouder in het register staan. -/
theorem art3_274_lid2_inschrijven (a i : Bool) (b : Option Vervallenverklaring) : (Royement.schuldeiser ⟨a, false⟩ b).machtigt = false ∧ (Royement.schuldeiser ⟨true, true⟩ none).machtigt = true ∧
    (Royement.schuldeiser ⟨true, true⟩ (some ⟨true, i⟩)).machtigt = i ∧ (Royement.schuldeiser ⟨true, true⟩ (some ⟨false, i⟩)).machtigt = false := by simp [Royement.machtigt]

/-- **Ook met een gewonnen proces blijft de hypotheek staan zolang de bank nog in beroep kan, of het vonnis niet is ingeschreven** (art. 3:274 lid 3 en 3:29 lid 4). -/
theorem art3_274_lid3_vonnis (b : Bool) : (Royement.doorRechter false b).machtigt = false ∧ (Royement.doorRechter b false).machtigt = false ∧ (Royement.doorRechter true true).machtigt = true := by cases b <;> decide

/-- Art. 3:275: een volmacht voor zo'n verklaring moet schriftelijk zijn; anders dan voor het vestigen (art. 3:260 lid 3) hoeft zij niet authentiek te zijn. -/
@[artikel "3:275"]
def art3_275_volmacht (schriftelijk : Bool) : Bool := schriftelijk

end Wetgeving.BurgerlijkWetboek
