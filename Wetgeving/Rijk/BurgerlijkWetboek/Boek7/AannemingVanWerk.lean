import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verjaring
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.AanbodEnAanvaarding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.ElektronischContracteren
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OnverschuldigdeBetaling
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Schuldeisersverzuim
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Tekortkoming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.WettelijkeRente
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Overeenkomsten

/-!
# Burgerlijk Wetboek Boek 7, titel 12: aanneming van werk (art. 7:750–7:764 en 7:757a, en afdeling 2: art. 7:765–7:769 en 7:765a)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Afdeling 1 (art. 7:750–7:764 en 7:757a) en afdeling 2 (art. 7:765–7:769 en 7:765a: de bouw van een woning voor een natuurlijk persoon buiten beroep of bedrijf) staan hier. Afdeling 2 geldt alleen voor zover art. 7:765 de overeenkomst eronder brengt (`art7_765_afdeling`).

Bedragen in centen; een percentage is naar beneden afgerond. Open normen ("redelijk", "tijdig", "waarschijnlijk", "redelijk belang", "had moeten ontdekken") zijn invoer. Een lid zonder regel heeft een docstring met de reden.

Leeskeuzes, op één plek:
- Art. 7:752 lid 2: de enige uitzondering op de tien procent is de tijdige waarschuwing. De plicht om aan een beperking mee te werken is een eigen plicht (`art7_752_lid2_meewerkplicht`); wat er volgt als de aannemer haar schendt, zegt de tekst niet.
- Art. 7:756 lid 1: "vóór de vastgestelde tijd van oplevering" is invoer (`waarschijnlijkVoorOplevering`).
- Art. 7:757: het `evenredig` bedrag is invoer. Als deel van een vaste prijs is het nooit meer dan die prijs. Nul betekent: geen aanspraak op grond van dit artikel. Opzet of grove schuld van de opdrachtgever is schuld in de zin van lid 2 ("aan zijn schuld te wijten"): dan geldt lid 1, tweede zin, ook als de zaak onder de aannemer lag.
- Art. 7:758 lid 1: "niet" slaat op het geheel: wie na de kennisgeving niet binnen een redelijke termijn keurt en dan aanvaardt of met aanwijzing van de gebreken weigert, wordt geacht te hebben aanvaard. Zwijgen, of weigeren zonder een gebrek te noemen, is dus aanvaarden.
- Art. 7:759 lid 1: "gebreken waarvoor de aannemer aansprakelijk is" zijn die van art. 7:758 lid 3 en 4 (`Oplevergebrek.aansprakelijk`).
- Art. 7:758 lid 4: de tekst zegt niet welk gevolg een niet-toegestane afwijking heeft. Hier vernietigbaar, zoals bij `halfdwingend`.
- Art. 7:762: ook wat alleen de leidinggevende wist en verzweeg, telt, want diens verzwijging "wordt gelijkgesteld met verzwijging door de aannemer". Het telt ook als de een het gebrek kende en de ander het verzweeg. Andere lezing: de aannemer moet het gebrek ook zelf kennen. Een beding hiertegen is vernietigbaar (3:40 lid 2), omdat het artikel alleen de opdrachtgever beschermt. Andere lezing: nietig.
- Art. 7:764 lid 2: bij een prijs naar werkelijke kosten trekt de besparing niet af; bij een vaste prijs wel. De drie grondslagen van de werkelijke kosten tellen op (`Opzeggingsprijs.bedrag`). De tekst zegt "berekend op grondslag van", niet "som van"; of de verrichte arbeid al in de gemaakte kosten zit, zoals loonkosten, zegt de tekst niet. Hier telt elk apart.
- Art. 7:764 lid 1: de bevoegdheid om op te zeggen kent geen voorwaarde, ook geen tijdstip; `art7_764_lid1_bevoegd` is altijd waar.
- Art. 7:760: "voor zover" geeft geen maatstaf; de uitkomst is `voorZover`, niet gekwantificeerd.
- Art. 7:761 lid 1: de verjaring begint nooit vóór het protest; de tweede zin schuift het begin alleen op ("pas").
- Art. 7:761 lid 3: de verlenging geldt voor het einde volgens lid 1 én lid 2 ("de vorige leden"), en alleen als de vordering zou verjaren tussen de mededeling en het moment waarop de aannemer onderzoek en herstel als beëindigd beschouwt. Dan loopt zij door tot zes maanden daarna (art. 3:320, `verlengTijdvak`). Andere lezing: via "overeenkomstig artikel 320" ook als zij binnen zes maanden na dat moment zou verjaren.
- Art. 7:761 lid 4: het verweer bestaat alleen als de aannemer aansprakelijk is en de prijs nog wordt gevorderd (`aansprakelijk && prijsVorderd`). Zonder die twee is er niets om tegen de prijs in te brengen; de verjaring doet daar niets aan af.
- Art. 7:765: ook een woning die voor een deel in natura wordt betaald valt eronder, want titel 12 geldt dan ook (art. 7:750 lid 2). Of het gebouwde een woning is, en of die een onroerende zaak of een bestanddeel daarvan is, is invoer.
- Art. 7:765a lid 1: "niet gedekt" beantwoordt de vraag "of" en voldoet. Zegt de informatie dat er dekking is, dan moeten de wijze, omvang, dekkingsgraad, looptijd en som erin staan.
- Art. 7:766 lid 1: een elektronische vorm volstaat volgens art. 6:227a lid 2, omdat 7:766 geen publieke tussenkomst vereist.
- Art. 7:766 lid 2: de drie dagen volgen de Algemene termijnenwet, zoals bij de koop van een woning (art. 7:2 lid 2). Zolang de akte niet ter hand is gesteld, loopt er geen termijn en mag de opdrachtgever altijd ontbinden. De datum van terhandstelling is invoer (het gedateerde ontvangstbewijs).
- Art. 7:766 lid 2, derde zin: een nieuwe overeenkomst later op de dag van de ontbinding is "nadat" en geeft geen tweede bedenktijd, zoals bij de koop van een woning (art. 7:2 lid 2).
- Art. 7:767: de opdrachtgever kan worden verplicht tot betalingen die "althans bij benadering" overeenstemmen met de voortgang van de bouw "of" met de waarde van wat hem is overgedragen. Lezing: het grotere van de twee (`verplichtTot` is het maximum): een betaling die bij de voortgang past, is niet te veel omdat de grond minder waard is. Andere lezing: de betaling moet bij beide passen, dan is de grens het kleinere. "Althans bij benadering" is hier exact gemodelleerd: de grens is een bedrag, geen marge.
- Art. 7:768 lid 2, 3 en 5: de termijnen van twee en drie maanden rekenen volgens de Algemene termijnenwet (`einddag`, art. 1–4 Atw). Valt de laatste dag op een zaterdag, zondag of feestdag, dan geldt de eerstvolgende dag die meetelt; art. 4 Atw sluit termijnen van drie maanden niet uit. Andere lezing: de nominale dag, zonder die wet. Dan is een brief op zondag 3 mei 2026, bij oplevering op 2 maart, te laat; hier is hij tijdig.
- Art. 7:769: de standaardregeling van art. 6:214 is invoer, zoals bij art. 7:755; of een overeenkomst met een consument daaronder valt, is hier niet beslist. Het tweede deel, art. 6:262 voor zover art. 7:768 dat nodig heeft, is een eigen regel (`art7_769_opschorting`). Een beding dat art. 6:262 buiten art. 7:768 om raakt, valt daar niet onder.


Niet uitgewerkt uit afdeling 2: de gevolgen van een afwijking van art. 7:765a (art. 6:74 e.v.) en van een ontbinding op grond van art. 7:766 lid 2; de rentevoet van art. 7:768 lid 5 (invoer). Die gevolgen zijn niet apart uitgewerkt.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (maandenLater)

/-- Art. 7:750 lid 1: aanneming van werk: buiten dienstbetrekking een werk van stoffelijke aard tot stand brengen tegen een prijs in geld. -/
@[artikel "7:750" 1]
def art7_750_aanneming (c : Contract) : Bool := match c.prestatie with
  | .werk .stoffelijkWerk inDienst _ => !inDienst && c.tegenprestatie == .geld
  | _ => false

/-- Art. 7:750 lid 2: geldt titel 12? Ook als de tegenprestatie niet (geheel) geld is, voor zover haar aard zich niet verzet. Leeskeuze: "bestaat … niet" ziet ook op werk om niet. -/
@[artikel "7:750" 1, artikel "7:750" 2]
def art7_750_titelGeldt (c : Contract) (aardVerzet : Bool) : Bool := match c.prestatie with
  | .werk .stoffelijkWerk inDienst _ => !inDienst && (c.tegenprestatie == .geld || !aardVerzet)
  | _ => false

/-- **De metselaar in loondienst is geen aannemer, en aanneming is nooit opdracht of koop.** -/
theorem art7_750_metselaar (z : Werkduur) (v : Bool) (c : Contract) : art7_750_aanneming ⟨.werk .stoffelijkWerk false z, .geld⟩ = true ∧ art7_750_aanneming ⟨.werk .stoffelijkWerk true z, .geld⟩ = false ∧
    art7_750_aanneming ⟨.werk .stoffelijkWerk false z, .anders⟩ = false ∧ art7_750_titelGeldt ⟨.werk .stoffelijkWerk false z, .anders⟩ v = !v ∧ art7_750_titelGeldt ⟨.werk .stoffelijkWerk true z, .geld⟩ v = false ∧ art7_750_titelGeldt ⟨.werk .stoffelijkWerk false z, .geld⟩ v = true ∧ art7_750_titelGeldt ⟨.werk .dienst false z, .geld⟩ v = false ∧ (art7_750_aanneming c = true → art7_400_opdracht c = false ∧ art7_1_koop c = false) := by
  refine ⟨rfl, rfl, rfl, by cases v <;> rfl, rfl, by cases v <;> rfl, rfl, fun h => ?_⟩
  obtain ⟨p, t⟩ := c
  cases p with
  | werk s d z => cases s <;> simp_all [art7_750_aanneming, art7_400_opdracht, art7_1_koop]
  | _ => simp_all [art7_750_aanneming]

/-! ## Afdeling 1: algemene regels (art. 7:751–7:764 en 7:757a) -/

/-! ### De uitbesteding (art. 7:751) -/

/-- Art. 7:751: hoe mag de aannemer uitbesteden? "onder zijn leiding" het hele werk; "ten aanzien van onderdelen ook de leiding". -/
@[artikel "7:751"]
def art7_751_uitbesteden (onderEigenLeiding alleenOnderdeel : Bool) : Bool := onderEigenLeiding || alleenOnderdeel

/-- Art. 7:751: uitbesteden mag "onverminderd zijn aansprakelijkheid voor de deugdelijke nakoming". Zijn eigen fout, zoals slecht toezicht, telt, en een fout van wie het werk uitvoert als die van een hulppersoon (art. 6:76). -/
@[artikel "7:751"]
def art7_751_oorzaak (eigenFout foutVanAnder : Bool) : Oorzaak := { schuld := eigenFout, schuldHulppersoon := foutVanAnder }

/-- **Wie het werk laat doen, blijft aansprakelijk voor de fout van wie het uitvoert én voor zijn eigen toezicht; uitbesteden zelf is geen fout.** Het hele werk met leiding en al uit handen geven mag niet. -/
theorem art7_751_onderaannemer (e f : Bool) : (art7_751_oorzaak e f).toerekenbaar = (e || f) ∧ art7_751_uitbesteden false false = false ∧
    art7_751_uitbesteden true false = true ∧ art7_751_uitbesteden false true = true := by cases e <;> cases f <;> decide

/-! ### De prijs (art. 7:752) -/

/-- Hoe de prijs is afgesproken (art. 7:752 lid 1 en 2). -/
@[artikel "7:752" 1, artikel "7:752" 2, artikel "7:752" 3]
inductive Prijsafspraak where
  /-- Een vaste prijs, bij het sluiten bepaald: lid 1 en 2 gelden niet. -/
  | vast (bedrag : Nat)
  /-- Een richtprijs: lid 2 geldt. -/
  | richtprijs (bedrag : Nat)
  /-- Lid 3: de prijs hangt af van de tijd die het werk kost, met een schatting vooraf. `geschat`: de prijs bij de geschatte duur; `werkelijk`: de afgesproken prijs bij de duur die het werd. Lid 2 geldt overeenkomstig, lid 1 niet. -/
  | naarGeschatteDuur (geschat werkelijk : Nat)
  /-- Geen prijs bepaald: lid 1, een redelijke prijs. -/
  | nietBepaald
  deriving DecidableEq, Repr

/-- Art. 7:752 lid 2 en 3: de grens van tien procent, naar beneden afgerond, boven een richtprijs (lid 2) of de prijs bij de geschatte tijdsduur (lid 3). -/
@[artikel "7:752" 2, artikel "7:752" 3]
def art7_752_grens (basis : Nat) : Nat := basis + basis / 10

/-- Art. 7:752 lid 2, tweede zin: de aannemer "zal binnen de grenzen van het redelijke aan zulke beperking of vereenvoudiging moeten meewerken". `vraagRedelijk`: wat de opdrachtgever vraagt, valt binnen die grenzen (open norm: invoer). `meewerkt`: de aannemer werkt mee. Een vraag die niet redelijk is, bindt hem niet. -/
@[artikel "7:752" 2]
def art7_752_lid2_meewerkplicht (vraagRedelijk meewerkt : Bool) : Bool := !vraagRedelijk || meewerkt

/-- Art. 7:752 lid 1 tot en met 3: welke prijs de opdrachtgever verschuldigd is. Zonder prijs of bij een richtprijs is dat een "redelijke prijs" (invoer, met oog voor wat de aannemer gewoonlijk vraagt en voor de verwachtingen die hij wekte). Een richtprijs, en ook de prijs bij een geschatte duur (lid 3), mag met niet meer dan 10%
worden overschreden, tenzij de aannemer "zo tijdig mogelijk" voor een verdere overschrijding waarschuwde (`gewaarschuwd`, invoer). Een vaste prijs is de afspraak zelf. -/
@[artikel "7:752" 1, artikel "7:752" 2, artikel "7:752" 3]
def art7_752_prijs (afspraak : Prijsafspraak) (redelijk : Nat) (gewaarschuwd : Bool) : Nat :=
  match afspraak with
  | .vast bedrag => bedrag
  | .nietBepaald => redelijk
  | .richtprijs richt => if gewaarschuwd then redelijk else min redelijk (art7_752_grens richt)
  | .naarGeschatteDuur geschat werkelijk => if gewaarschuwd then werkelijk else min werkelijk (art7_752_grens geschat)

/-- **Een richtprijs van € 1.000 wordt niet meer dan € 1.100, tenzij de aannemer tijdig waarschuwde.** Een uurprijs met een schatting van 100 uur mag zonder waarschuwing niet boven de prijs van 110 uur uitkomen. -/
theorem art7_752_richtprijs : art7_752_prijs (.richtprijs 100000) 120000 false = 110000 ∧ art7_752_prijs (.richtprijs 100000) 120000 true = 120000 ∧ art7_752_prijs (.richtprijs 100000) 90000 false = 90000 ∧
    art7_752_prijs (.naarGeschatteDuur 500000 525000) 450000 false = 525000 ∧ art7_752_prijs (.naarGeschatteDuur 500000 600000) 450000 false = 550000 ∧ art7_752_prijs (.naarGeschatteDuur 500000 600000) 450000 true = 600000 ∧
    art7_752_prijs (.vast 100000) 120000 false = 100000 ∧ art7_752_prijs .nietBepaald 120000 false = 120000 ∧ art7_752_grens 105 = 115 := by decide

/-- **Wie voor een overschrijding waarschuwt, moet daarna meewerken als de opdrachtgever het werk redelijkerwijs kleiner wil maken.** Een onredelijke vraag bindt hem niet. -/
theorem art7_752_meewerken : art7_752_lid2_meewerkplicht true false = false ∧ art7_752_lid2_meewerkplicht true true = true ∧ art7_752_lid2_meewerkplicht false false = true := by decide

/-! ### Prijsverhoging na het sluiten (art. 7:753) en voor extra werk (art. 7:755) -/

/-- Een kostenverhoging na het sluiten van de overeenkomst (art. 7:753). Alle velden zijn feiten of open normen. -/
@[artikel "7:753" 1, artikel "7:753" 2, artikel "7:753" 3]
structure Kostenverhoging where
  /-- Lid 1: de omstandigheden ontstonden of kwamen aan het licht na het sluiten. -/
  naSluiten : Bool := false
  /-- Lid 1: de aannemer moest bij het bepalen van de prijs met de kans op zulke omstandigheden rekening houden. -/
  kansInPrijs : Bool := false
  /-- Lid 1: de omstandigheden zijn niet aan de aannemer toe te rekenen als `oorzaak.toerekenbaar` onwaar is (art. 6:75). -/
  oorzaak : Oorzaak := {}
  /-- Lid 2: de verhoging komt door onjuiste gegevens van de opdrachtgever die voor de prijsbepaling van belang zijn. -/
  onjuisteGegevens : Bool := false
  /-- Lid 2: de aannemer had de onjuistheid vóór het vaststellen van de prijs behoren te ontdekken. -/
  onjuistheidBehoordeTeOntdekken : Bool := false
  /-- Lid 3: de aannemer heeft de opdrachtgever zo spoedig mogelijk voor de noodzaak van een prijsverhoging gewaarschuwd. -/
  gewaarschuwd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:753 lid 1 en 3: mag de rechter de prijs op vordering van de aannemer aanpassen? Na het sluiten, niet aan de aannemer toe te rekenen, zonder dat hij met de kans hoefde te rekenen, en na tijdige waarschuwing. De bijzondere regel voor de prijs naast de algemene wijziging van art. 6:258. -/
@[artikel "7:753" 1, artikel "7:753" 3]
def Kostenverhoging.rechterPast (k : Kostenverhoging) : Bool :=
  k.naSluiten && !k.oorzaak.toerekenbaar && !k.kansInPrijs && k.gewaarschuwd

/-- Art. 7:753 lid 2 en 3: mag de aannemer de prijs zonder de rechter aanpassen? Bij onjuiste gegevens van de opdrachtgever, tenzij de aannemer de onjuistheid had behoren te ontdekken, en na tijdige waarschuwing. -/
@[artikel "7:753" 2, artikel "7:753" 3]
def Kostenverhoging.aannemerPast (k : Kostenverhoging) : Bool :=
  k.onjuisteGegevens && !k.onjuistheidBehoordeTeOntdekken && k.gewaarschuwd

/-- **Na het sluiten kan de rechter de prijs verhogen, alleen als de aannemer tijdig heeft gewaarschuwd en het niet aan hem ligt; zelf aanpassen mag hij alleen bij onjuiste gegevens van de opdrachtgever.** Een kostenverhoging door zijn eigen fout geeft hem niets. -/
theorem art7_753_verhoging : ({ naSluiten := true, gewaarschuwd := true } : Kostenverhoging).rechterPast = true ∧ ({ naSluiten := true } : Kostenverhoging).rechterPast = false ∧ ({ naSluiten := true, gewaarschuwd := true, kansInPrijs := true } : Kostenverhoging).rechterPast = false ∧ ({ naSluiten := true, gewaarschuwd := true, oorzaak := { schuld := true } } : Kostenverhoging).rechterPast = false ∧ ({ onjuisteGegevens := true, gewaarschuwd := true } : Kostenverhoging).aannemerPast = true ∧ ({ onjuisteGegevens := true, gewaarschuwd := true, onjuistheidBehoordeTeOntdekken := true } : Kostenverhoging).aannemerPast = false ∧ ({ onjuisteGegevens := true } : Kostenverhoging).aannemerPast = false ∧ ({ gewaarschuwd := true } : Kostenverhoging).aannemerPast = false ∧ ({ gewaarschuwd := true } : Kostenverhoging).rechterPast = false := by decide

/-- Art. 7:755: een prijsverhoging voor door de opdrachtgever gewenste toevoegingen of veranderingen. Alleen als de aannemer "tijdig heeft gewezen op de noodzaak", tenzij de opdrachtgever die noodzaak "uit zichzelf had moeten begrijpen" (invoer). -/
@[artikel "7:755"]
def art7_755_verhoging (tijdigGewezen opdrachtgeverMoestBegrijpen : Bool) : Bool :=
  tijdigGewezen || opdrachtgeverMoestBegrijpen

/-- Art. 7:755, tweede zin: het gevolg van een beding dat van art. 7:755 afwijkt ten nadele van de opdrachtgever. Dat mag alleen bij een standaardregeling als bedoeld in art. 6:214; de feiten daarvoor gaan naar `art6_214_geldt`. -/
@[artikel "7:755"]
def art7_755_beding (tenNadele bedrijfOfBeroep soortEnSectorAangewezen commissieBenoemdEnBesluit goedgekeurd afgekondigdMetGoedkeuring : Bool) : Geldigheid :=
  halfdwingend tenNadele (art6_214_geldt bedrijfOfBeroep soortEnSectorAangewezen commissieBenoemdEnBesluit goedgekeurd afgekondigdMetGoedkeuring)

/-- **Voor extra werk krijgt de aannemer geen prijsverhoging, tenzij hij tijdig heeft gewaarschuwd of de opdrachtgever het zelf had moeten zien; alleen een standaardregeling mag daarvan afwijken.** -/
theorem art7_755_gewezen : art7_755_verhoging false false = false ∧ art7_755_verhoging true false = true ∧ art7_755_verhoging false true = true ∧ art7_755_beding true false false false false false = .vernietigbaar ∧ art7_755_beding true true true true true true = .geldig ∧ art7_755_beding false false false false false false = .geldig := by decide

/-! ### Waarschuwen (art. 7:754) -/

/-- Waarvoor de aannemer moet waarschuwen (art. 7:754 lid 1). -/
@[artikel "7:754" 1]
inductive Waarschuwingsreden where
  /-- Onjuistheden in de opdracht. -/
  | onjuistheidOpdracht
  /-- Gebreken of ongeschiktheid van zaken van de opdrachtgever, daaronder begrepen de grond waarop hij een werk laat uitvoeren. -/
  | zaakOpdrachtgever
  /-- Fouten of gebreken in plannen, tekeningen, berekeningen, bestekken of uitvoeringsvoorschriften van de opdrachtgever. -/
  | plannenOpdrachtgever
  deriving DecidableEq, Repr

/-- Art. 7:754 lid 1: moet de aannemer waarschuwen? Ja, voor zover hij het "kende of redelijkerwijs behoorde te kennen" (invoer). Dit geldt op dezelfde manier voor elke reden. -/
@[artikel "7:754" 1]
def Waarschuwingsreden.plicht (r : Waarschuwingsreden) (kendOfBehoorde : Bool) : Bool :=
  match r with
  | .onjuistheidOpdracht | .zaakOpdrachtgever | .plannenOpdrachtgever => kendOfBehoorde

/-- Art. 7:754 lid 2: een waarschuwing bij een bouwwerk geschiedt schriftelijk en ondubbelzinnig, en wijst de opdrachtgever tijdig op de mogelijke gevolgen voor de deugdelijke nakoming. "Tijdig" is een open norm: invoer. -/
@[artikel "7:754" 2]
structure Bouwwaarschuwing where
  schriftelijk : Bool := false
  ondubbelzinnig : Bool := false
  /-- Tijdig gewezen op de mogelijke gevolgen voor de deugdelijke nakoming. -/
  gevolgenTijdigGewezen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:754 lid 2, eerste zin: de eisen van de waarschuwing bij een bouwwerk, uit de feiten afgeleid. -/
@[artikel "7:754" 2]
def Bouwwaarschuwing.geldig (w : Bouwwaarschuwing) : Bool :=
  w.schriftelijk && w.ondubbelzinnig && w.gevolgenTijdigGewezen

/-- Art. 7:754 lid 1 en 2: heeft de aannemer zijn waarschuwingsplicht geschonden? `gewaarschuwd`: hij waarschuwde; bij een bouwwerk moet dat ook voldoen aan lid 2 (`w`). -/
@[artikel "7:754" 1, artikel "7:754" 2]
def Waarschuwingsreden.geschonden (r : Waarschuwingsreden) (kendOfBehoorde bouwwerk gewaarschuwd : Bool) (w : Bouwwaarschuwing) : Bool :=
  r.plicht kendOfBehoorde && !(gewaarschuwd && (!bouwwerk || w.geldig))

/-- Art. 7:754 lid 2, tweede zin: het gevolg van een beding dat lid 2 ten nadele van de opdrachtgever wijzigt. Ten nadele van een opdrachtgever die een natuurlijk persoon is buiten beroep of bedrijf (`Partij.consument`) kan daarvan niet worden afgeweken; anders wel. Lid 2 gaat alleen over een bouwwerk. Het gevolg is dat van `halfdwingend`. -/
@[artikel "7:754" 2]
def art7_754_lid2_beding (bouwwerk : Bool) (opdrachtgever : Partij) (tenNadele : Bool) : Geldigheid :=
  halfdwingend (bouwwerk && tenNadele) (!opdrachtgever.consument)

/-- **Bij een bouwwerk telt alleen een schriftelijke, ondubbelzinnige waarschuwing die tijdig de gevolgen noemt, en een consument kan daarvan niet ten nadele afwijken.** Bij ander werk volstaat een gewone waarschuwing. -/
theorem art7_754_bouw (r : Waarschuwingsreden) : let w : Bouwwaarschuwing := { schriftelijk := true, ondubbelzinnig := true, gevolgenTijdigGewezen := true }
    r.geschonden true true true w = false ∧ r.geschonden true true true { w with schriftelijk := false } = true ∧ r.geschonden true true true { w with ondubbelzinnig := false } = true ∧
    r.geschonden true true true { w with gevolgenTijdigGewezen := false } = true ∧ r.geschonden true false true {} = false ∧ r.geschonden true false false w = true ∧ r.geschonden false true false {} = false ∧
    art7_754_lid2_beding true ⟨true, false⟩ true = .vernietigbaar ∧ art7_754_lid2_beding true ⟨false, false⟩ true = .geldig ∧ art7_754_lid2_beding false ⟨true, false⟩ true = .geldig := by
  cases r <;> decide

/-! ### Ontbinden vóór de oplevering (art. 7:756) -/

/-- Art. 7:756 lid 1: op vordering van de opdrachtgever kan de rechter ontbinden, al vóór de oplevering, als "indien reeds vóór de vastgestelde tijd van oplevering waarschijnlijk wordt dat het werk niet op tijd of niet behoorlijk zal worden opgeleverd". `waarschijnlijk` is een open norm: invoer. `waarschijnlijkVoorOplevering`: dat het waarschijnlijk werd, gebeurde vóór de vastgestelde tijd van oplevering (feit: invoer). -/
@[artikel "7:756" 1]
def art7_756_lid1_ontbinden (opdrachtgeverVordert waarschijnlijk nietOpTijdOfNietBehoorlijk waarschijnlijkVoorOplevering : Bool) : Bool :=
  opdrachtgeverVordert && waarschijnlijk && nietOpTijdOfNietBehoorlijk && waarschijnlijkVoorOplevering

/-- Art. 7:756 lid 2: op vordering van de aannemer kan de rechter ontbinden als "reeds vóór de oplevering waarschijnlijk wordt" (`waarschijnlijkVoorOplevering`: feit, invoer) dat de opdrachtgever niet tijdig of niet behoorlijk voldoet, of dat de aannemer de overeenkomst "niet zal kunnen uitvoeren" (`kanNietUitvoeren`) door een omstandigheid die hem niet kan worden toegerekend (art. 6:75). Lid 3 (de rechter bepaalt de gevolgen en kan voorwaarden stellen) is een oordeel van de rechter en hier geen regel. -/
@[artikel "7:756" 2]
def art7_756_lid2_ontbinden (aannemerVordert waarschijnlijk waarschijnlijkVoorOplevering opdrachtgeverTekort kanNietUitvoeren : Bool)
    (omstandigheid : Oorzaak) : Bool :=
  aannemerVordert && waarschijnlijk && waarschijnlijkVoorOplevering && (opdrachtgeverTekort || (kanNietUitvoeren && !omstandigheid.toerekenbaar))

/-- **Vóór de oplevering ontbindt de rechter alleen als de ander het vordert en het waarschijnlijk is dat het misgaat. Is dat pas na de vastgestelde tijd van oplevering waarschijnlijk geworden, dan geeft lid 1 geen grond; een tekortkoming die de aannemer verweten kan worden, geeft hem geen recht om te ontbinden.** -/
theorem art7_756_voorOplevering : art7_756_lid1_ontbinden true true true true = true ∧ art7_756_lid1_ontbinden true false true true = false ∧ art7_756_lid1_ontbinden true true true false = false ∧ art7_756_lid1_ontbinden false true true true = false ∧ art7_756_lid1_ontbinden true true false true = false ∧
    art7_756_lid2_ontbinden true true true false true {} = true ∧ art7_756_lid2_ontbinden true true true false false {} = false ∧ art7_756_lid2_ontbinden true true true false true ({ schuld := true } : Oorzaak) = false ∧
    art7_756_lid2_ontbinden true true true true false ({ schuld := true } : Oorzaak) = true ∧ art7_756_lid2_ontbinden false true true true true {} = false ∧ art7_756_lid2_ontbinden true false true true true {} = false := by decide

/-- **Wordt pas na de oplevering waarschijnlijk dat het misgaat, dan geeft lid 2 de aannemer geen grond, wat er ook misgaat.** -/
@[artikel "7:756" 2]
theorem art7_756_lid2_naOplevering (vordert waarschijnlijk tekort kanNiet : Bool) (o : Oorzaak) :
    art7_756_lid2_ontbinden vordert waarschijnlijk false tekort kanNiet o = false := by
  simp [art7_756_lid2_ontbinden]

/-! ### De prijs bij opzegging (art. 7:764 lid 2) -/

/-- Wat de opdrachtgever bij opzegging verschuldigd is (art. 7:764 lid 2). Lid 1 (opzeggen "te allen tijde", geheel of gedeeltelijk) kent geen voorwaarde: zie `art7_764_lid1_bevoegd`. Ook bij een gedeeltelijke opzegging gaat lid 2 uit van "de voor het gehele werk geldende prijs"; wat de aannemer dan bespaart, is alleen minder. -/
@[artikel "7:764" 2]
inductive Opzeggingsprijs where
  /-- De prijs voor het gehele werk. -/
  | vast (prijs : Nat)
  /-- Afhankelijk van de werkelijk te maken kosten: de gemaakte kosten, de verrichte arbeid en de winst die over het gehele werk zou zijn gemaakt. -/
  | werkelijkeKosten (gemaakteKosten verrichteArbeid winstOverHeelWerk : Nat)
  deriving DecidableEq, Repr

/-- Art. 7:764 lid 2: het bedrag. Bij een vaste prijs gaan de besparingen eraf, niet onder nul. Bij werkelijke kosten trekt de besparing niet af (leeskeuze). De betaling is tegen aflevering van het voltooide werk; dat is geen bedrag en staat hier niet. -/
@[artikel "7:764" 2]
def Opzeggingsprijs.bedrag (p : Opzeggingsprijs) (besparing : Nat) : Nat :=
  match p with
  | .vast prijs => prijs - besparing
  | .werkelijkeKosten gemaakteKosten verrichteArbeid winstOverHeelWerk => gemaakteKosten + verrichteArbeid + winstOverHeelWerk

/-- **Bij opzegging betaalt de opdrachtgever de prijs voor het hele werk minus de besparing, of bij werkelijke kosten de kosten, de arbeid en de winst.** -/
theorem art7_764_bedrag : (Opzeggingsprijs.vast 2000000).bedrag 300000 = 1700000 ∧ (Opzeggingsprijs.vast 100).bedrag 300 = 0 ∧ (Opzeggingsprijs.werkelijkeKosten 900000 400000 200000).bedrag 0 = 1500000 := by decide

/-- Art. 7:764 lid 1: de opdrachtgever is "te allen tijde" bevoegd de overeenkomst geheel of gedeeltelijk op te zeggen. Er is geen voorwaarde, dus de bevoegdheid bestaat altijd; of de opzegging geheel of gedeeltelijk is, maakt niet uit. -/
@[artikel "7:764" 1]
def art7_764_lid1_bevoegd (_geheelOfGedeeltelijk : Bool) : Bool := true

/-- Art. 7:764 lid 2: wat de opdrachtgever na "zulke opzegging", geheel of gedeeltelijk, betaalt. De tekst gaat in beide gevallen uit van "de voor het gehele werk geldende prijs"; bij een gedeeltelijke opzegging is alleen de besparing kleiner. -/
@[artikel "7:764" 2]
def art7_764_lid2_verschuldigd (_geheel : Bool) (prijs : Opzeggingsprijs) (besparing : Nat) : Nat := prijs.bedrag besparing

/-- **De opdrachtgever kan altijd opzeggen, ook gedeeltelijk, en betaalt dan de prijs voor het hele werk min wat de aannemer bespaart.** Zegt hij een kwart op en bespaart dat € 3.000 op een prijs van € 20.000, dan betaalt hij € 17.000. -/
theorem art7_764_opzeggen (geheel : Bool) : art7_764_lid1_bevoegd geheel = true ∧ art7_764_lid2_verschuldigd geheel (.vast 2000000) 300000 = 1700000 := ⟨rfl, by cases geheel <;> decide⟩

/-! ### Het verlies van de zaak (art. 7:757) en het dossier (art. 7:757a) -/

/-- Een zaak waarop of waaraan het werk moet worden uitgevoerd, gaat teniet of raakt verloren (art. 7:757). -/
@[artikel "7:757" 1, artikel "7:757" 2]
structure ZaakVerlies where
  /-- Lid 1: de uitvoering is daardoor onmogelijk geworden. -/
  onmogelijk : Bool := false
  /-- Lid 1: de oorzaak; zij is niet aan de aannemer toe te rekenen als `toerekenbaar` onwaar is (art. 6:75). -/
  oorzaak : Oorzaak := {}
  /-- Lid 2: de zaak bevond zich onder de aannemer. -/
  zaakOnderAannemer : Bool := false
  /-- Lid 2: het tenietgaan was aan de opdrachtgever te wijten. -/
  schuldOpdrachtgever : Bool := false
  /-- Lid 1, tweede zin: opzet of grove schuld van de opdrachtgever. -/
  opzetOfGroveSchuldOpdrachtgever : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:757 lid 1 en 2: wat de aannemer krijgt. Was de uitvoering niet onmogelijk, of is het tenietgaan aan hem toe te rekenen: niets. Lag de zaak bij hem en was de opdrachtgever niet schuldig, ook niet met opzet of grove schuld: niets (lid 2). Opzet of grove schuld van de opdrachtgever is schuld in de zin van lid 2 ("aan zijn schuld te wijten"). Dan geldt lid 1, tweede zin, ook als de zaak onder de aannemer lag: wat art. 7:764 lid 2 geeft. Anders een evenredig deel van de prijs op grondslag van de verrichte arbeid en gemaakte kosten: `evenredig` is die open norm, invoer, en als deel van een vaste prijs nooit meer dan die prijs. -/
@[artikel "7:757" 1, artikel "7:757" 2]
def ZaakVerlies.vergoeding (z : ZaakVerlies) (evenredig : Nat) (prijs : Opzeggingsprijs) (besparing : Nat) : Nat :=
  if !(z.onmogelijk && !z.oorzaak.toerekenbaar) then 0
  else if z.zaakOnderAannemer && !(z.schuldOpdrachtgever || z.opzetOfGroveSchuldOpdrachtgever) then 0
  else if z.opzetOfGroveSchuldOpdrachtgever then prijs.bedrag besparing
  else match prijs with
    | .vast p => min evenredig p
    | .werkelijkeKosten .. => evenredig

/-- **Gaat de zaak zonder schuld van de aannemer teniet, dan krijgt hij een evenredig deel, maar niet als de zaak onder hem lag en de opdrachtgever niet schuldig was.** Bij opzet of grove schuld van de opdrachtgever krijgt hij wat hij bij opzegging zou krijgen, ook als de zaak onder hem lag. -/
theorem art7_757_verlies : let z : ZaakVerlies := { onmogelijk := true }
    z.vergoeding 500000 (.vast 2000000) 300000 = 500000 ∧ z.vergoeding 2500000 (.vast 2000000) 300000 = 2000000 ∧ z.vergoeding 500000 (.werkelijkeKosten 1 1 1) 0 = 500000 ∧ { z with zaakOnderAannemer := true }.vergoeding 500000 (.vast 2000000) 300000 = 0 ∧ { z with zaakOnderAannemer := true, schuldOpdrachtgever := true }.vergoeding 500000 (.vast 2000000) 300000 = 500000 ∧ { z with opzetOfGroveSchuldOpdrachtgever := true }.vergoeding 500000 (.vast 2000000) 300000 = 1700000 ∧ { z with oorzaak := { schuld := true } }.vergoeding 500000 (.vast 2000000) 300000 = 0 ∧ { z with zaakOnderAannemer := true, opzetOfGroveSchuldOpdrachtgever := true }.vergoeding 500000 (.vast 2000000) 300000 = 1700000 := by decide

/-- Het dossier dat de aannemer bij een bouwwerk aan de opdrachtgever geeft (art. 7:757a). -/
@[artikel "7:757a"]
structure Opleverdossier where
  /-- Onder a: tekeningen en berekeningen van het bouwwerk en de installaties. -/
  tekeningenEnBerekeningen : Bool := false
  /-- Onder a: een beschrijving van de toegepaste materialen en installaties. -/
  materialenEnInstallaties : Bool := false
  /-- Onder a: de gebruiksfuncties van het bouwwerk. -/
  gebruiksfuncties : Bool := false
  /-- Onder b: de gegevens en bescheiden die nodig zijn voor gebruik en onderhoud. -/
  gebruikEnOnderhoud : Bool := false
  /-- "Volledig inzicht" in de nakoming en de werkzaamheden: open norm, invoer. -/
  volledigInzicht : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:757a: het dossier bevat in ieder geval de onderdelen a en b en geeft volledig inzicht. -/
@[artikel "7:757a"]
def Opleverdossier.compleet (d : Opleverdossier) : Bool :=
  d.tekeningenEnBerekeningen && d.materialenEnInstallaties && d.gebruiksfuncties && d.gebruikEnOnderhoud && d.volledigInzicht

/-- Art. 7:757a: het dossier is verplicht bij een bouwwerk, zodra de aannemer heeft gemeld dat het klaar is om te worden opgeleverd (kennisgeving als in art. 7:758 lid 1). -/
@[artikel "7:757a"]
def art7_757a_verplicht (bouwwerk kennisgeving : Bool) : Bool := bouwwerk && kennisgeving

/-- **Een bouwer die het werk klaar meldt, moet een dossier geven dat ook de gegevens voor het onderhoud bevat.** Zonder die gegevens is het dossier niet compleet. -/
theorem art7_757a_dossier : art7_757a_verplicht true true = true ∧ art7_757a_verplicht false true = false ∧ art7_757a_verplicht true false = false ∧ ({ tekeningenEnBerekeningen := true, materialenEnInstallaties := true, gebruiksfuncties := true, volledigInzicht := true } : Opleverdossier).compleet = false ∧ ({ tekeningenEnBerekeningen := true, materialenEnInstallaties := true, gebruiksfuncties := true, gebruikEnOnderhoud := true, volledigInzicht := true } : Opleverdossier).compleet = true := by decide

/-! ### Oplevering en gebreken bij oplevering (art. 7:758) -/

/-- De reactie van de opdrachtgever op de kennisgeving dat het werk klaar is (art. 7:758 lid 1). -/
@[artikel "7:758" 1]
inductive Reactie where
  /-- Geen reactie. -/
  | geen
  /-- Aanvaardt het werk, al dan niet onder voorbehoud. -/
  | aanvaard
  /-- Weigert onder aanwijzing van de gebreken. -/
  | weigertMetAanwijzing
  /-- Weigert zonder aanwijzing van de gebreken. -/
  | weigertZonderAanwijzing
  deriving DecidableEq, Repr

/-- Art. 7:758 lid 1: wordt de opdrachtgever geacht het werk stilzwijgend te hebben aanvaard? Ja, als de aannemer te kennen gaf dat het klaar is, de redelijke termijn voorbij is (`termijnVoorbij`, open norm), en de opdrachtgever het niet binnen die termijn heeft gekeurd en
toen aanvaard, al dan niet onder voorbehoud, of geweigerd "onder aanwijzing van de gebreken". -/
@[artikel "7:758" 1]
def art7_758_lid1_stilzwijgend (kennisgeving termijnVoorbij keurdeEnReageerdeOpTijd : Bool) (reactie : Reactie) : Bool :=
  kennisgeving && termijnVoorbij && !(keurdeEnReageerdeOpTijd && (reactie == .aanvaard || reactie == .weigertMetAanwijzing))

/-- Art. 7:758 lid 1, tweede zin: na de aanvaarding, uitdrukkelijk of stilzwijgend, wordt het werk als opgeleverd beschouwd. -/
@[artikel "7:758" 1]
def art7_758_lid1_opgeleverd (kennisgeving termijnVoorbij keurdeEnReageerdeOpTijd : Bool) (reactie : Reactie) : Bool :=
  reactie == .aanvaard || art7_758_lid1_stilzwijgend kennisgeving termijnVoorbij keurdeEnReageerdeOpTijd reactie

/-- **Wie na de melding "het is klaar" niets doet, heeft na een redelijke termijn het werk aanvaard.** Weigeren helpt alleen als hij op tijd keurt en de gebreken noemt. Zonder melding, of zolang de termijn loopt, is zwijgen geen aanvaarding. -/
theorem art7_758_lid1_zwijgen (k t : Bool) : art7_758_lid1_opgeleverd true true k .geen = true ∧ art7_758_lid1_opgeleverd true true k .weigertZonderAanwijzing = true ∧
    art7_758_lid1_opgeleverd true true true .weigertMetAanwijzing = false ∧ art7_758_lid1_opgeleverd true true false .weigertMetAanwijzing = true ∧
    art7_758_lid1_opgeleverd false t k .geen = false ∧ art7_758_lid1_opgeleverd true false k .geen = false := by cases k <;> cases t <;> decide

/-- **Wie het werk op tijd keurt en aanvaardt, heeft het uitdrukkelijk aanvaard en niet stilzwijgend; opgeleverd is het in beide gevallen.** -/
theorem art7_758_lid1_aanvaard (g t k : Bool) : art7_758_lid1_opgeleverd g t k .aanvaard = true ∧ art7_758_lid1_stilzwijgend g t true .aanvaard = false := by
  cases g <;> cases t <;> cases k <;> decide

/-- Art. 7:758 lid 2: na de oplevering is het werk voor risico van de opdrachtgever. Hij blijft de prijs verschuldigd, ook als het werk teniet gaat of achteruitgaat door een oorzaak die niet aan de aannemer kan worden toegerekend. Bij een toerekenbare oorzaak zegt lid 2 niets; die aansprakelijkheid (art. 6:74 e.v.) is hier niet uitgewerkt. -/
@[artikel "7:758" 2]
def art7_758_lid2_prijsBlijft (opgeleverd : Bool) (oorzaak : Oorzaak) : Bool :=
  opgeleverd && !oorzaak.toerekenbaar

/-- **Na de oplevering blijft de opdrachtgever de prijs verschuldigd bij een oorzaak die niet aan de aannemer kan worden toegerekend. Vóór de oplevering geeft lid 2 die grond niet, en ook niet bij een toerekenbare oorzaak.** -/
theorem art7_758_lid2_risico : art7_758_lid2_prijsBlijft true {} = true ∧ art7_758_lid2_prijsBlijft true { schuld := true } = false ∧ art7_758_lid2_prijsBlijft false {} = false := by decide

/-- Een gebrek dat er bij de oplevering was (art. 7:758 lid 3 en 4). -/
@[artikel "7:758" 3, artikel "7:758" 4]
structure Oplevergebrek where
  /-- De opdrachtgever heeft het gebrek bij de oplevering ontdekt. -/
  ontdekt : Bool := false
  /-- Het had de opdrachtgever bij de oplevering redelijkerwijs moeten opvallen: open norm, invoer. Wie het ontdekte, had het ook kunnen zien. -/
  ontdekbaar : Bool := false
  /-- Het gebrek is aan de aannemer toe te rekenen als `oorzaak.toerekenbaar` waar is (art. 6:75). -/
  oorzaak : Oorzaak := {}
  deriving DecidableEq, Repr

/-- Art. 7:758 lid 3 en 4: is de aannemer aansprakelijk voor een gebrek bij de oplevering? Dat vereist toerekening. Bij een gewoon werk niet als de opdrachtgever het had moeten ontdekken (lid 3). Bij een bouwwerk wel voor elk gebrek dat niet is ontdekt, ook als het ontdekbaar was (lid 4). -/
@[artikel "7:758" 3, artikel "7:758" 4]
def Oplevergebrek.aansprakelijk (g : Oplevergebrek) (bouwwerk : Bool) : Bool :=
  g.oorzaak.toerekenbaar && (if bouwwerk then !g.ontdekt else !(g.ontdekbaar || g.ontdekt))

/-- **Bij een gewoon werk is de aannemer niet aansprakelijk voor wat de opdrachtgever had moeten zien; bij een bouwwerk wel, tenzij het gebrek is ontdekt.** -/
theorem art7_758_lid3_lid4 : ({ oorzaak := { schuld := true } } : Oplevergebrek).aansprakelijk false = true ∧ ({ oorzaak := { schuld := true }, ontdekbaar := true } : Oplevergebrek).aansprakelijk false = false ∧ ({ oorzaak := { schuld := true }, ontdekbaar := true } : Oplevergebrek).aansprakelijk true = true ∧ ({ oorzaak := { schuld := true }, ontdekt := true, ontdekbaar := true } : Oplevergebrek).aansprakelijk true = false ∧ ({ ontdekbaar := true } : Oplevergebrek).aansprakelijk true = false := by decide

/-- Art. 7:758 lid 4, tweede en derde zin, bij een bouwwerk: het gevolg van een beding dat de aansprakelijkheid van lid 4 ten nadele van de opdrachtgever wijzigt. Een opdrachtgever die een natuurlijk persoon is buiten beroep of bedrijf, kan daarvan niet afwijken; een ander alleen als het "uitdrukkelijk in de overeenkomst is opgenomen". De tekst zegt niet welk gevolg een niet-toegestane afwijking heeft; hier dat van `halfdwingend`. -/
@[artikel "7:758" 4]
def art7_758_lid4_beding (bouwwerk : Bool) (opdrachtgever : Partij) (tenNadele uitdrukkelijk : Bool) : Geldigheid :=
  halfdwingend (bouwwerk && tenNadele) (!opdrachtgever.consument && uitdrukkelijk)

/-- **Een consument kan de aansprakelijkheid van een bouwer voor niet-ontdekte gebreken niet verkleinen, ook niet uitdrukkelijk; een ander kan dat wel, mits uitdrukkelijk.** Bij ander werk dan een bouwwerk geldt lid 4 niet. -/
theorem art7_758_lid4_bouw : art7_758_lid4_beding true ⟨true, false⟩ true true = .vernietigbaar ∧ art7_758_lid4_beding true ⟨false, false⟩ true true = .geldig ∧ art7_758_lid4_beding true ⟨false, false⟩ true false = .vernietigbaar ∧ art7_758_lid4_beding false ⟨true, false⟩ true false = .geldig := by decide

/-! ### Herstel na de oplevering (art. 7:759) -/

/-- Art. 7:759 lid 1, eerste deel: na de oplevering moet de opdrachtgever de aannemer de gelegenheid geven de gebreken "die het werk na oplevering vertoont" binnen een redelijke termijn weg te nemen, tenzij dat van hem niet kan worden gevergd (open norm, invoer). `aansprakelijkVoorGebrek`: de aannemer is voor dat gebrek aansprakelijk (`Oplevergebrek.aansprakelijk`, art. 7:758 lid 3 en 4). -/
@[artikel "7:759" 1]
def art7_759_lid1_herstelkans (aansprakelijkVoorGebrek nietGevergd : Bool) : Bool :=
  aansprakelijkVoorGebrek && !nietGevergd

/-- Art. 7:759 lid 1, slot: "onverminderd de aansprakelijkheid van de aannemer voor schade ten gevolge van de gebrekkige oplevering". `aansprakelijk`: de aansprakelijkheid voor het gebrek bij de oplevering (`Oplevergebrek.aansprakelijk`, art. 7:758 lid 3 en 4). `hersteld`: het gebrek is hersteld. Herstel neemt de schade die al is ontstaan niet weg, dus die aansprakelijkheid verandert niet. -/
@[artikel "7:759" 1]
def art7_759_lid1_schade (aansprakelijk _hersteld : Bool) : Bool := aansprakelijk

/-- Art. 7:759 lid 2: kan de opdrachtgever herstel vorderen? Ja, tenzij de kosten "in geen verhouding zouden staan tot het belang van de opdrachtgever bij herstel in plaats van schadevergoeding" (open norm, invoer). De andere middelen van art. 6:88 staan in Boek 6. -/
@[artikel "7:759" 2]
def art7_759_lid2_herstel (aansprakelijkVoorGebrek geenVerhouding : Bool) : Bool :=
  aansprakelijkVoorGebrek && !geenVerhouding

/-- **De opdrachtgever moet de aannemer eerst de kans geven het gebrek te herstellen, en herstel vorderen kan hij pas als dat niet onevenredig is.** Is de aannemer niet aansprakelijk, bijvoorbeeld omdat de opdrachtgever het gebrek bij de oplevering had moeten zien, dan is er niets te herstellen. -/
theorem art7_759_herstel : art7_759_lid1_herstelkans true false = true ∧ art7_759_lid1_herstelkans true true = false ∧ art7_759_lid2_herstel true true = false ∧ art7_759_lid2_herstel true false = true ∧ art7_759_lid1_herstelkans (({ oorzaak := { schuld := true } } : Oplevergebrek).aansprakelijk false) false = true ∧
    art7_759_lid1_herstelkans (({ oorzaak := { schuld := true }, ontdekbaar := true } : Oplevergebrek).aansprakelijk false) false = false ∧ art7_759_lid2_herstel (({ oorzaak := { schuld := true }, ontdekbaar := true } : Oplevergebrek).aansprakelijk false) false = false := by decide

/-- **Herstel neemt de schade die de gebrekkige oplevering al veroorzaakte niet weg: de aansprakelijkheid blijft, ook na herstel.** Een gebrek bij de oplevering waarvoor de aannemer niet aansprakelijk is, geeft ook geen schadeplicht. -/
theorem art7_759_schade : art7_759_lid1_schade (({ oorzaak := { schuld := true } } : Oplevergebrek).aansprakelijk false) true = true ∧ art7_759_lid1_schade (({ oorzaak := { schuld := true } } : Oplevergebrek).aansprakelijk false) false = true ∧ art7_759_lid1_schade (({} : Oplevergebrek).aansprakelijk false) true = false := by decide

/-! ### Gebreken van de uitvoering (art. 7:760) -/

/-- Waar een ondeugdelijke uitvoering aan ligt (art. 7:760 lid 1 tot en met 3). -/
@[artikel "7:760" 1, artikel "7:760" 2, artikel "7:760" 3]
inductive Uitvoeringsoorzaak where
  /-- Lid 1: gebreken of ongeschiktheid van materialen of hulpmiddelen van de aannemer. -/
  | materiaalAannemer
  /-- Lid 2: gebreken of ongeschiktheid van zaken van de opdrachtgever, daaronder begrepen de grond. -/
  | zaakOpdrachtgever
  /-- Lid 3: fouten of gebreken in plannen, tekeningen, berekeningen, bestekken of uitvoeringsvoorschriften van de opdrachtgever. -/
  | plannenOpdrachtgever
  deriving DecidableEq, Repr

/-- Wie draagt de gevolgen van een ondeugdelijke uitvoering? `aannemer`: bij zijn eigen materiaal. `opdrachtgever`: bij zijn zaken of plannen. `voorZover`: als de aannemer zijn waarschuwingsplicht (art. 7:754 lid 1) schond of anderszins tekortschoot in deskundigheid of zorgvuldigheid; de tekst zegt "voor zover" en geeft geen maatstaf, dus niet gekwantificeerd. -/
inductive Gevolgenverdeling where
  /-- De aannemer draagt de gevolgen. -/
  | aannemer
  /-- De opdrachtgever draagt de gevolgen. -/
  | opdrachtgever
  /-- Voor zover de aannemer tekortschoot: het deel naar de aannemer, de rest naar de opdrachtgever. -/
  | voorZover
  deriving DecidableEq, Repr

/-- Art. 7:760 lid 1 tot en met 3: de verdeling van de gevolgen. `waarschuwingGeschonden`: de aannemer schond art. 7:754 (`Waarschuwingsreden.geschonden`). `tekortInDeskundigheid`: hij schoot anderszins tekort (invoer). -/
@[artikel "7:760" 1, artikel "7:760" 2, artikel "7:760" 3]
def Uitvoeringsoorzaak.verdeling (o : Uitvoeringsoorzaak) (waarschuwingGeschonden tekortInDeskundigheid : Bool) : Gevolgenverdeling :=
  match o with
  | .materiaalAannemer => .aannemer
  | .zaakOpdrachtgever | .plannenOpdrachtgever =>
    if waarschuwingGeschonden || tekortInDeskundigheid then .voorZover else .opdrachtgever

/-- **Materiaal van de aannemer is zijn zaak; de zaken en plannen van de opdrachtgever komen op hem alleen voor zover hij zijn waarschuwing of zijn vakmanschap verzaakte.** -/
theorem art7_760_verdeling : Uitvoeringsoorzaak.materiaalAannemer.verdeling true true = .aannemer ∧ Uitvoeringsoorzaak.zaakOpdrachtgever.verdeling false false = .opdrachtgever ∧ Uitvoeringsoorzaak.plannenOpdrachtgever.verdeling true false = .voorZover ∧ Uitvoeringsoorzaak.zaakOpdrachtgever.verdeling false true = .voorZover := by decide

/-- **Wie bij een bouwwerk alleen mondeling waarschuwt voor slechte grond, draagt zelf mee in de gevolgen; wie het schriftelijk en duidelijk doet, niet.** -/
theorem art7_760_waarschuwen : let w : Bouwwaarschuwing := { ondubbelzinnig := true, gevolgenTijdigGewezen := true }
    Uitvoeringsoorzaak.zaakOpdrachtgever.verdeling (Waarschuwingsreden.zaakOpdrachtgever.geschonden true true true w) false = .voorZover ∧
    Uitvoeringsoorzaak.zaakOpdrachtgever.verdeling (Waarschuwingsreden.zaakOpdrachtgever.geschonden true true true { w with schriftelijk := true }) false = .opdrachtgever := by decide

/-! ### Verjaring van gebreken (art. 7:761) en verborgen gebreken (art. 7:762) -/

/-- Een vordering wegens een gebrek in het opgeleverde werk (art. 7:761). -/
@[artikel "7:761" 1, artikel "7:761" 2]
structure Gebrekvordering where
  /-- De dag van oplevering. -/
  opgeleverd : Dag
  /-- Lid 1: de dag waarop de opdrachtgever heeft geprotesteerd; `none`: nog niet. -/
  protest : Option Dag := none
  /-- Lid 1, tweede zin: de laatste dag van de termijn die de opdrachtgever de aannemer stelde om het gebrek weg te nemen. -/
  herstelTermijnEinde : Option Dag := none
  /-- Lid 1, tweede zin: de dag waarop de aannemer te kennen gaf het gebrek niet te zullen herstellen. -/
  afgifte : Option Dag := none
  /-- Lid 2: een bouwwerk (twintig jaren na de oplevering) of een ander werk (tien jaren). -/
  bouwwerk : Bool := false
  /-- Lid 3: de dag waarop de aannemer de opdrachtgever meedeelt dat hij het gebrek zal onderzoeken of herstellen; `none`: nog niet. -/
  onderzoekVan : Option Dag := none
  /-- Lid 3: de dag waarop de aannemer het onderzoek en de herstelpogingen kennelijk als beëindigd beschouwt; `none`: nog niet. -/
  onderzoekTot : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 7:761 lid 1: vanaf wanneer loopt de termijn van twee jaren? Na het protest; met een hersteltermijn pas bij het einde daarvan, of zoveel eerder als de aannemer te kennen gaf niet te zullen herstellen, maar nooit vóór het protest. `none`: nog niet begonnen. -/
@[artikel "7:761" 1]
def Gebrekvordering.beginLid1 (g : Gebrekvordering) : Option Dag :=
  match g.protest, g.herstelTermijnEinde with
  | none, _ => none
  | some p, none => some p
  | some p, some e => (eerste (some e) g.afgifte).map (max p)

/-- Art. 7:761 lid 1: de laatste dag van de termijn van twee jaren (de termijn begint de dag erna). -/
@[artikel "7:761" 1]
def Gebrekvordering.lid1Laatste (g : Gebrekvordering) : Option Dag :=
  g.beginLid1.map fun b => ({ feit := b, jaren := 2 } : Verjaringstermijn).laatsteDag

/-- Art. 7:761 lid 2: de absolute grens, twintig jaren na de oplevering voor een bouwwerk en tien jaren in alle andere gevallen ("in ieder geval"). -/
@[artikel "7:761" 2]
def Gebrekvordering.lid2Laatste (g : Gebrekvordering) : Dag :=
  ({ feit := g.opgeleverd, jaren := if g.bouwwerk then 20 else 10 } : Verjaringstermijn).laatsteDag

/-- Art. 7:761 lid 3: de termijn die lid 1 en 2 geven, verlengd volgens art. 3:320 (`verlengTijdvak`, Boek 3) voor het tijdvak van de mededeling van de aannemer tot het moment waarop hij het onderzoek en de herstelpogingen als beëindigd beschouwt. `e`: de laatste dag volgens lid 1 en 2. Valt die niet "tussen" die twee momenten, dan verandert er niets, en zonder mededeling ook niet; zonder einde is er nog geen einde van het tijdvak. -/
@[artikel "7:761" 3]
def art7_761_lid3_verlenging (van tot : Option Dag) (e : Dag) : Option Dag :=
  match van with
  | none => some e
  | some v => if tot.all (decide <| e ≤ ·) then verlengTijdvak v tot e else some e

/-- Art. 7:761 lid 1, 2 en 3 samen: de laatste dag waarop de vordering niet is verjaard. Eerst de eerste van lid 1 en lid 2, dan de verlenging van lid 3. `none`: het onderzoek of de herstelpoging loopt nog, dus de verjaring is nog niet afgelopen. -/
@[artikel "7:761" 1, artikel "7:761" 2, artikel "7:761" 3]
def Gebrekvordering.laatsteDag (g : Gebrekvordering) : Option Dag :=
  (eerste g.lid1Laatste (some g.lid2Laatste)).bind fun e => art7_761_lid3_verlenging g.onderzoekVan g.onderzoekTot e

/-- Art. 7:761 lid 4: de verjaring van lid 1 tot en met 3 (`_verjaard`) doet niet af aan het recht om het gebrek tegen een prijsvordering in te brengen, als vermindering of schadevergoeding. Dat blijft zolang de aannemer aansprakelijk is en de prijs nog wordt gevorderd, ook als de vordering is verjaard. -/
@[artikel "7:761" 4]
def art7_761_lid4_verweer (_verjaard aansprakelijk prijsVorderd : Bool) : Bool :=
  aansprakelijk && prijsVorderd

/-- **Vraagt de aannemer na jaren alsnog de prijs, dan mag de opdrachtgever het gebrek daartegen inbrengen, ook als zijn eigen vordering is verjaard.** Is de aannemer niet aansprakelijk, of vraagt hij geen prijs, dan valt er niets in te brengen. -/
theorem art7_761_lid4_verweerVoorwaarden (g : Gebrekvordering) (d : Dag) (a p : Bool) :
    art7_761_lid4_verweer (isVerjaard g.laatsteDag d) true true = true ∧ art7_761_lid4_verweer (isVerjaard g.laatsteDag d) a p = (a && p) := ⟨rfl, rfl⟩

/-- **Twee jaar na het protest, en nooit later dan tien jaar na een gewone oplevering of twintig jaar na een bouwwerk, tenzij de aannemer onderzoek of herstel aankondigt (lid 3); een hersteltermijn schuift de start op.** De laatste dag is twee jaar na het protest, of na het einde van de hersteltermijn. -/
theorem art7_761_termijnen : let op := Datum.nr ⟨2026, 3, 1⟩
    ({ opgeleverd := op, protest := some (Datum.nr ⟨2026, 4, 1⟩) } : Gebrekvordering).laatsteDag = some (Datum.nr ⟨2028, 4, 1⟩) ∧
    ({ opgeleverd := op, protest := some (Datum.nr ⟨2026, 4, 1⟩), herstelTermijnEinde := some (Datum.nr ⟨2026, 6, 1⟩) } : Gebrekvordering).laatsteDag = some (Datum.nr ⟨2028, 6, 1⟩) ∧
    ({ opgeleverd := op, protest := some (Datum.nr ⟨2026, 4, 1⟩), herstelTermijnEinde := some (Datum.nr ⟨2026, 6, 1⟩), afgifte := some (Datum.nr ⟨2026, 5, 1⟩) } : Gebrekvordering).laatsteDag = some (Datum.nr ⟨2028, 5, 1⟩) ∧
    ({ opgeleverd := op, protest := some (Datum.nr ⟨2026, 4, 1⟩), herstelTermijnEinde := some (Datum.nr ⟨2026, 6, 1⟩), afgifte := some (Datum.nr ⟨2026, 3, 5⟩) } : Gebrekvordering).laatsteDag = some (Datum.nr ⟨2028, 4, 1⟩) ∧
    ({ opgeleverd := op } : Gebrekvordering).laatsteDag = some (Datum.nr ⟨2036, 3, 1⟩) ∧
    ({ opgeleverd := op, bouwwerk := true } : Gebrekvordering).laatsteDag = some (Datum.nr ⟨2046, 3, 1⟩) ∧
    isVerjaard ({ opgeleverd := op, protest := some (Datum.nr ⟨2026, 4, 1⟩) } : Gebrekvordering).laatsteDag (Datum.nr ⟨2028, 4, 2⟩) = true := by decide +kernel

/-- **Onderzoekt of herstelt de aannemer, dan schuift de verjaring op tot zes maanden na het einde daarvan, maar alleen als zij anders in dat tijdvak zou aflopen.** Valt het einde van de termijn vóór of na het tijdvak, dan verandert er niets; lopend onderzoek zonder einde houdt de verjaring open. -/
theorem art7_761_lid3 : let op := Datum.nr ⟨2026, 3, 1⟩; let pr := some (Datum.nr ⟨2026, 4, 1⟩)
    ({ opgeleverd := op, protest := pr, onderzoekVan := some (Datum.nr ⟨2027, 10, 1⟩), onderzoekTot := some (Datum.nr ⟨2028, 6, 1⟩) } : Gebrekvordering).laatsteDag = some (Datum.nr ⟨2028, 12, 1⟩) ∧
    ({ opgeleverd := op, protest := pr, onderzoekVan := some (Datum.nr ⟨2027, 10, 1⟩), onderzoekTot := some (Datum.nr ⟨2028, 2, 1⟩) } : Gebrekvordering).laatsteDag = some (Datum.nr ⟨2028, 4, 1⟩) ∧
    ({ opgeleverd := op, protest := pr, onderzoekVan := some (Datum.nr ⟨2027, 10, 1⟩), onderzoekTot := some (Datum.nr ⟨2028, 4, 1⟩) } : Gebrekvordering).laatsteDag = some (Datum.nr ⟨2028, 10, 1⟩) ∧
    ({ opgeleverd := op, protest := pr, onderzoekVan := some (Datum.nr ⟨2029, 1, 1⟩), onderzoekTot := some (Datum.nr ⟨2029, 6, 1⟩) } : Gebrekvordering).laatsteDag = some (Datum.nr ⟨2028, 4, 1⟩) ∧
    ({ opgeleverd := op, protest := pr, onderzoekVan := some (Datum.nr ⟨2027, 10, 1⟩) } : Gebrekvordering).laatsteDag = none ∧
    isVerjaard ({ opgeleverd := op, protest := pr, onderzoekVan := some (Datum.nr ⟨2027, 10, 1⟩), onderzoekTot := some (Datum.nr ⟨2028, 6, 1⟩) } : Gebrekvordering).laatsteDag (Datum.nr ⟨2028, 12, 1⟩) = false ∧
    isVerjaard ({ opgeleverd := op, protest := pr, onderzoekVan := some (Datum.nr ⟨2027, 10, 1⟩), onderzoekTot := some (Datum.nr ⟨2028, 6, 1⟩) } : Gebrekvordering).laatsteDag (Datum.nr ⟨2028, 12, 2⟩) = true := by decide +kernel

/-- Wat iemand van een verborgen gebrek wist en zei (art. 7:762). -/
@[artikel "7:762"]
structure Verzwijging where
  kende : Bool := false
  verzweeg : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:762: een verborgen gebrek (`verborgen`) dat de aannemer kende en verzweeg. Verzwijging door wie hij met de leiding over de uitvoering belastte, "wordt gelijkgesteld met verzwijging door de aannemer" (zie de moduledoc). -/
@[artikel "7:762"]
def art7_762_verzwegen (verborgen : Bool) (aannemer leidinggevende : Verzwijging) : Bool :=
  verborgen && (aannemer.kende || leidinggevende.kende) && (aannemer.verzweeg || leidinggevende.verzweeg)

/-- Art. 7:762: een beding dat de aansprakelijkheid voor zo'n gebrek uitsluit of beperkt, of haar aan een kortere verjaring onderwerpt dan art. 7:761. Het gevolg is dat van art. 3:40 lid 2 (`halfdwingend`; zie de moduledoc). -/
@[artikel "7:762"]
def art7_762_beding (verborgen : Bool) (aannemer leidinggevende : Verzwijging) (uitgeslotenOfBeperkt kortereVerjaring : Bool) : Geldigheid :=
  halfdwingend (art7_762_verzwegen verborgen aannemer leidinggevende && (uitgeslotenOfBeperkt || kortereVerjaring)) false

/-- **Een aannemer kan zich niet indekken tegen een gebrek dat hij kende en verzweeg, en ook niet tegen wat zijn uitvoerder verzweeg.** Wat niemand wist, wat is gemeld, of wat gewoon te zien was, mag wel worden uitgesloten. -/
theorem art7_762_verzwijging (a : Verzwijging) (k : Bool) : let ja : Verzwijging := ⟨true, true⟩
    art7_762_beding true ja a true false = .vernietigbaar ∧ art7_762_beding true a ja true false = .vernietigbaar ∧ art7_762_beding true a ja false true = .vernietigbaar ∧
    art7_762_beding true ⟨true, false⟩ ⟨false, true⟩ true false = .vernietigbaar ∧ art7_762_beding true a ja false false = .geldig ∧
    art7_762_beding true ⟨k, false⟩ ⟨true, false⟩ true true = .geldig ∧ art7_762_beding true ⟨false, k⟩ ⟨false, true⟩ true true = .geldig ∧ art7_762_beding false a ja true true = .geldig := by
  rcases a with ⟨x, v⟩; cases x <;> cases v <;> cases k <;> decide

/-! ### Overlijden of arbeidsongeschiktheid van de aannemer (art. 7:763) -/

/-- Art. 7:763: na het sluiten sterft de aannemer of wordt hij duurzaam arbeidsongeschikt. Dan kan ieder van beide partijen beëindigen, als hij daar naar de aard van de overeenkomst een "redelijk belang" bij heeft (open norm, invoer). -/
@[artikel "7:763"]
def art7_763_beeindigen (naSluiten overlijdenOfDuurzaamArbeidsongeschikt redelijkBelang : Bool) : Bool :=
  naSluiten && overlijdenOfDuurzaamArbeidsongeschikt && redelijkBelang

/-- Art. 7:763: bij beëindiging betaalt de opdrachtgever een vergoeding voor de reeds verrichte arbeid en gemaakte kosten, "naar redelijkheid te bepalen". De hoogte is een open norm en staat hier niet. -/
@[artikel "7:763"]
def art7_763_vergoeding (beeindigd : Bool) : Bool := beeindigd

/-- **Overlijden of duurzame arbeidsongeschiktheid van de aannemer na het sluiten geeft een beëindigingsrecht als er redelijk belang bij is; dan betaalt de opdrachtgever voor het gedane werk.** -/
theorem art7_763_beeindigen_vergoeding : art7_763_beeindigen true true true = true ∧ art7_763_beeindigen true true false = false ∧ art7_763_beeindigen false true true = false ∧ art7_763_vergoeding (art7_763_beeindigen true true true) = true ∧ art7_763_vergoeding false = false := by decide

/-! ## Afdeling 2: de bouw van een woning voor een natuurlijk persoon (art. 7:765–7:769 en 7:765a) -/

/-! ### Het toepassingsgebied (art. 7:765) -/

/-- Art. 7:765: deze afdeling geldt voor aanneming van werk die strekt tot de bouw van een woning, bestaande uit een onroerende zaak of een bestanddeel daarvan, in opdracht van een natuurlijk persoon die niet handelt in de uitoefening van een beroep of bedrijf. Aanneming in de zin van art. 7:750, ook als de tegenprestatie niet geheel geld is (lid 2; `aardVerzet`: haar aard verzet zich daartegen); `bouwtWoning` en `onroerendeZaakOfBestanddeel` zijn invoer. -/
@[artikel "7:765"]
def art7_765_afdeling (c : Contract) (opdrachtgever : Partij) (bouwtWoning onroerendeZaakOfBestanddeel : Bool) (aardVerzet : Bool := false) : Bool :=
  art7_750_titelGeldt c aardVerzet && bouwtWoning && onroerendeZaakOfBestanddeel && opdrachtgever.consument

/-- **Alleen een natuurlijk persoon die buiten beroep of bedrijf een woning laat bouwen, valt onder afdeling 2.** Een bedrijf of een rechtspersoon valt er niet onder, en werk in dienst evenmin. Wie deels met een stuk grond betaalt, wel. -/
theorem art7_765_scope : art7_765_afdeling ⟨.werk .stoffelijkWerk false .geen, .geld⟩ ⟨true, false⟩ true true = true ∧ art7_765_afdeling ⟨.werk .stoffelijkWerk false .geen, .geld⟩ ⟨true, true⟩ true true = false ∧ art7_765_afdeling ⟨.werk .stoffelijkWerk false .geen, .geld⟩ ⟨false, false⟩ true true = false ∧ art7_765_afdeling ⟨.werk .stoffelijkWerk false .geen, .geld⟩ ⟨true, false⟩ false true = false ∧ art7_765_afdeling ⟨.werk .stoffelijkWerk true .geen, .geld⟩ ⟨true, false⟩ true true = false ∧ art7_765_afdeling ⟨.werk .stoffelijkWerk false .geen, .geld⟩ ⟨true, false⟩ true false = false ∧
    art7_765_afdeling ⟨.werk .stoffelijkWerk false .geen, .anders⟩ ⟨true, false⟩ true true = true ∧ art7_765_afdeling ⟨.werk .stoffelijkWerk false .geen, .anders⟩ ⟨true, false⟩ true true true = false := by decide

/-! ### De zekerheid vóór het aanbod (art. 7:765a) -/

/-- Art. 7:765a lid 1: of en op welke wijze de nakoming en de aansprakelijkheid door een verzekering of andere financiële zekerheid zijn gedekt. `nietGedekt`: de informatie zegt dat die er niet is of niet zal zijn; "of" beantwoord met nee is ook informeren (leeskeuze). `gedekt`: "op welke wijze", en de vier onderdelen die de tekst "in ieder geval" noemt. -/
@[artikel "7:765a" 1]
inductive Dekkingsvermelding where
  /-- Niet gedekt: de informatie zegt dat. -/
  | nietGedekt
  /-- Gedekt: de informatie noemt de wijze (een verzekering of een andere financiële zekerheid) en ziet op de omvang, de dekkingsgraad, de looptijd en de som. -/
  | gedekt (wijze omvang dekkingsgraad looptijd som : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:765a lid 1: wat de aannemer de opdrachtgever vóór de binding meedeelt. Alle velden zijn feiten of open normen. -/
@[artikel "7:765a" 1]
structure Dekkingsinformatie where
  /-- Lid 1, eerste zin: voordat de opdrachtgever gebonden is aan de overeenkomst of aan een daartoe strekkend aanbod. -/
  voorBinding : Bool := false
  /-- Lid 1, eerste zin: schriftelijk, op papier of elektronisch zoals art. 6:227a lid 1 dat toelaat. -/
  schriftelijk : Bool := false
  /-- Lid 1, eerste zin: ondubbelzinnig. -/
  ondubbelzinnig : Bool := false
  /-- Lid 1, tweede zin: op een voor de opdrachtgever duidelijke en begrijpelijke wijze. Open norm: invoer. -/
  begrijpelijk : Bool := false
  /-- Lid 1: of en, zo ja, op welke wijze de nakoming en de aansprakelijkheid is of zal worden gedekt. -/
  dekking : Dekkingsvermelding
  deriving DecidableEq, Repr

/-- Art. 7:765a lid 1: voldoet de informatie aan de eisen? Ja, als zij vóór de binding schriftelijk, ondubbelzinnig en begrijpelijk is, en de dekking is vermeld: niet gedekt, of gedekt met de wijze en de vier onderdelen. -/
@[artikel "7:765a" 1]
def Dekkingsinformatie.voldoet (i : Dekkingsinformatie) : Bool :=
  i.voorBinding && i.schriftelijk && i.ondubbelzinnig && i.begrijpelijk &&
    (match i.dekking with
      | .nietGedekt => true
      | .gedekt wijze omvang dekkingsgraad looptijd som => wijze && omvang && dekkingsgraad && looptijd && som)

/-- Art. 7:765a lid 1: de plicht van de aannemer bij een overeenkomst onder afdeling 2. -/
@[artikel "7:765a" 1]
def art7_765a_lid1 (afdeling : Bool) (i : Dekkingsinformatie) : Bool := !afdeling || i.voldoet

/-- Art. 7:765a lid 2: de informatie van lid 1 is een onderdeel van de overeenkomst, als zij is gegeven en de overeenkomst tot stand komt. De gevolgen van een afwijking (art. 6:74 e.v.) zijn hier niet uitgewerkt. -/
@[artikel "7:765a" 2]
def art7_765a_lid2_onderdeel (gegeven overeenkomstTotStand : Bool) : Bool := gegeven && overeenkomstTotStand

/-- **Vóór de binding moet de aannemer schriftelijk, ondubbelzinnig en begrijpelijk zeggen of, en hoe, zijn werk gedekt is.** Zegt hij dat het gedekt is, dan moet hij ook zeggen hoe, met omvang, dekkingsgraad, looptijd en som. Een elektronisch document dat art. 6:227a lid 1 volgt, telt als schriftelijk. -/
theorem art7_765a_informatie : let i : Dekkingsinformatie := { voorBinding := true, schriftelijk := true, ondubbelzinnig := true, begrijpelijk := true, dekking := .nietGedekt }
    art7_765a_lid1 true i = true ∧ art7_765a_lid1 true ({ i with dekking := .gedekt true true true true false }) = false ∧ art7_765a_lid1 true ({ i with dekking := .gedekt false true true true true }) = false ∧ art7_765a_lid1 true ({ i with dekking := .gedekt true false true true true }) = false ∧
    art7_765a_lid1 true ({ i with dekking := .gedekt true true false true true }) = false ∧ art7_765a_lid1 true ({ i with dekking := .gedekt true true true false true }) = false ∧ art7_765a_lid1 true ({ i with dekking := .gedekt true true true true true }) = true ∧ art7_765a_lid1 true ({ i with voorBinding := false }) = false ∧ art7_765a_lid1 false ({ i with voorBinding := false }) = true ∧ art7_765a_lid1 true ({ i with schriftelijk := (⟨true, true, true, true⟩ : ElektronischeVorm).alsSchriftelijk }) = true ∧ art7_765a_lid2_onderdeel true true = true ∧ art7_765a_lid2_onderdeel true false = false := by decide +kernel

/-! ### De vorm en de bedenktijd (art. 7:766) -/

/-- Art. 7:766 lid 3: de leden 1 en 2 gelden niet voor een woning op grond die de opdrachtgever al toebehoort, tenzij de overeenkomst met de koop van die grond samenhangt. -/
@[artikel "7:766" 3]
def art7_766_lid3_uitzondering (grondOpdrachtgever metKoopVanGrond : Bool) : Bool := grondOpdrachtgever && !metKoopVanGrond

/-- **De uitzondering van lid 3 geldt op eigen grond, tenzij de koop van die grond samenhangt met de overeenkomst; op andermans grond geldt zij nooit.** -/
theorem art7_766_lid3_uitzonderingEigenGrond : art7_766_lid3_uitzondering true false = true ∧ art7_766_lid3_uitzondering true true = false ∧ art7_766_lid3_uitzondering false false = false ∧ art7_766_lid3_uitzondering false true = false := by decide

/-- Art. 7:766 lid 1 tot en met 3: gelden de leden 1 en 2 voor deze overeenkomst? Ja, als zij onder art. 7:765 valt en lid 3 haar niet uitzondert. -/
@[artikel "7:766" 1, artikel "7:766" 2, artikel "7:766" 3]
def art7_766_geldt (afdeling uitgezonderd : Bool) : Bool := afdeling && !uitgezonderd

/-- Art. 7:766 lid 1: is de overeenkomst schriftelijk aangegaan? Op papier, of elektronisch zoals art. 6:227a lid 2 dat toelaat; 7:766 vereist geen publieke tussenkomst. Geldt de regel niet, dan is er geen eis. -/
@[artikel "7:766" 1]
def art7_766_lid1_vorm (geldt schriftelijk : Bool) (elektronisch : Option ElektronischeVorm) : Bool :=
  !geldt || schriftelijk || elektronisch.any fun e => e.volstaatVoorOvereenkomst false

/-- Art. 7:766 lid 2, eerste zin: de tussen partijen opgemaakte akte, of een afschrift, moet aan de opdrachtgever ter hand worden gesteld. -/
@[artikel "7:766" 2]
def art7_766_lid2_terhandstelling (geldt terHandGesteld : Bool) : Bool := !geldt || terHandGesteld

/-- **Geldt de regel van lid 2 niet, dan is er geen eis van terhandstelling. Geldt zij wel, dan moet de akte ter hand zijn gesteld.** -/
theorem art7_766_lid2_terhandstellingVoorwaarden : art7_766_lid2_terhandstelling false false = true ∧ art7_766_lid2_terhandstelling false true = true ∧ art7_766_lid2_terhandstelling true false = false ∧ art7_766_lid2_terhandstelling true true = true := by decide

/-- Art. 7:766 lid 2, eerste zin: "desverlangd tegen afgifte aan de aannemer van een gedateerd ontvangstbewijs": vraagt de aannemer erom, dan geeft de opdrachtgever het. -/
@[artikel "7:766" 2]
def art7_766_lid2_ontvangstbewijs (verlangd gedateerdAfgegeven : Bool) : Bool := !verlangd || gedateerdAfgegeven

/-- **Alleen op verzoek hoeft de opdrachtgever voor ontvangst te tekenen.** -/
theorem art7_766_lid2_tekenen : art7_766_lid2_ontvangstbewijs true false = false ∧ art7_766_lid2_ontvangstbewijs true true = true ∧ art7_766_lid2_ontvangstbewijs false false = true := by decide

/-- Art. 7:766 lid 2, tweede zin: de drie dagen na de terhandstelling, rekenend volgens de Algemene termijnenwet. `none`: nog niet ter hand gesteld, dan loopt er geen termijn. Dezelfde termijn als bij de koop van een woning (art. 7:2 lid 2). -/
@[artikel "7:766" 2]
def art7_766_lid2_laatsteDag (terHandGesteld : Option Dag) : Option Dag :=
  terHandGesteld.bind fun d => AlgemeneTermijnenwet.einddag d (.dagen 3)

/-- Art. 7:766 lid 2, derde zin: komt binnen zes maanden na de ontbinding weer een overeenkomst tot stand tussen dezelfde partijen over dezelfde woning, dan ontstaat het recht niet opnieuw. `true`: het recht ontstaat. -/
@[artikel "7:766" 2]
def art7_766_lid2_ontstaat (eerderOntbonden : Option Dag) (totStand : Dag) (zelfdePartijenEnWoning : Bool) : Bool :=
  !(zelfdePartijenEnWoning && eerderOntbonden.any fun d => decide (d ≤ totStand) && decide (totStand ≤ maandenLater d 6))

/-- **Ontbinden en dezelfde dag opnieuw tekenen geeft geen tweede bedenktijd.** Een ontbinding van ná de nieuwe overeenkomst telt niet mee. -/
theorem art7_766_lid2_zelfdeDag : art7_766_lid2_ontstaat (some (Datum.nr ⟨2026, 3, 2⟩)) (Datum.nr ⟨2026, 3, 2⟩) true = false ∧ art7_766_lid2_ontstaat (some (Datum.nr ⟨2026, 3, 2⟩)) (Datum.nr ⟨2026, 3, 1⟩) true = true ∧ art7_766_lid2_ontstaat none (Datum.nr ⟨2026, 3, 2⟩) true = true := by decide +kernel

/-- Art. 7:766 lid 2: mag de opdrachtgever op dag `d` ontbinden? Het recht moet ontstaan, de overeenkomst moet tot stand zijn gekomen, en `d` ligt niet na de laatste dag van de termijn. Leeskeuze, als bij art. 7:2 lid 2: zolang er niets ter hand is gesteld, is er geen laatste dag en mag hij altijd ontbinden. -/
@[artikel "7:766" 2]
def art7_766_lid2_magOntbinden (geldt : Bool) (totStand : Dag) (eerderOntbonden terHandGesteld : Option Dag) (zelfdePartijenEnWoning : Bool) (d : Dag) : Bool :=
  geldt && art7_766_lid2_ontstaat eerderOntbonden totStand zelfdePartijenEnWoning && decide (totStand ≤ d) && ((art7_766_lid2_laatsteDag terHandGesteld).all fun l => decide (d ≤ l))

/-- **Op de dag van de terhandstelling mag de opdrachtgever ontbinden, en zolang er niets ter hand is gesteld, loopt geen termijn en mag hij altijd ontbinden.** Ontbinden op 2 maart 2026 is toegestaan als de akte op 2 maart ter hand is gesteld; zonder terhandstelling mag hij ook op 1 juni 2026 nog ontbinden. -/
theorem art7_766_lid2_magOntbindenGrenzen : art7_766_lid2_magOntbinden true (Datum.nr ⟨2026, 3, 2⟩) none (some (Datum.nr ⟨2026, 3, 2⟩)) true (Datum.nr ⟨2026, 3, 2⟩) = true ∧ art7_766_lid2_magOntbinden true (Datum.nr ⟨2026, 3, 2⟩) none none false (Datum.nr ⟨2026, 6, 1⟩) = true := by decide +kernel

/-- **Een woning op grond die de opdrachtgever al heeft, vraagt niets van dit alles, tenzij hij die grond in verband met de bouw koopt. Op andermans grond vraagt zij een schriftelijke overeenkomst, een akte ter hand en drie dagen om te ontbinden.** Een akte die nog niet ter hand is gesteld, start de termijn niet. -/
theorem art7_766_vorm_bedenktijd : art7_766_lid1_vorm (art7_766_geldt true false) false none = false ∧ art7_766_lid1_vorm (art7_766_geldt true false) true none = true ∧ art7_766_lid1_vorm (art7_766_geldt true (art7_766_lid3_uitzondering true false)) false none = true ∧ art7_766_lid1_vorm (art7_766_geldt true (art7_766_lid3_uitzondering true true)) false none = false ∧ art7_766_lid1_vorm (art7_766_geldt true false) false (some (⟨true, true, true, true⟩ : ElektronischeVorm)) = true ∧ art7_766_lid1_vorm (art7_766_geldt true false) false (some (⟨true, true, true, false⟩ : ElektronischeVorm)) = false ∧ art7_766_lid2_terhandstelling (art7_766_geldt true false) false = false ∧ art7_766_lid2_laatsteDag none = none ∧ art7_766_lid2_laatsteDag (some (Datum.nr ⟨2026, 3, 2⟩)) = some (Datum.nr ⟨2026, 3, 5⟩) ∧ art7_766_lid2_laatsteDag (some (Datum.nr ⟨2026, 4, 2⟩)) = some (Datum.nr ⟨2026, 4, 8⟩) := by decide +kernel

/-- **Na een ontbinding krijgt dezelfde opdrachtgever voor dezelfde woning binnen zes maanden geen tweede bedenktijd.** Ontbonden op 2 maart 2026: een overeenkomst op 2 september geeft geen recht, een op 3 september wel. Ontbinden kan tot en met de derde dag na de terhandstelling op 2 maart: tot en met 5 maart. -/
theorem art7_766_lid2_tweedeKeer : art7_766_lid2_ontstaat (some (Datum.nr ⟨2026, 3, 2⟩)) (Datum.nr ⟨2026, 9, 2⟩) true = false ∧ art7_766_lid2_ontstaat (some (Datum.nr ⟨2026, 3, 2⟩)) (Datum.nr ⟨2026, 9, 3⟩) true = true ∧ art7_766_lid2_ontstaat (some (Datum.nr ⟨2026, 3, 2⟩)) (Datum.nr ⟨2026, 9, 2⟩) false = true ∧ art7_766_lid2_magOntbinden true (Datum.nr ⟨2026, 3, 2⟩) none (some (Datum.nr ⟨2026, 3, 2⟩)) true (Datum.nr ⟨2026, 3, 5⟩) = true ∧ art7_766_lid2_magOntbinden true (Datum.nr ⟨2026, 3, 2⟩) none (some (Datum.nr ⟨2026, 3, 2⟩)) true (Datum.nr ⟨2026, 3, 6⟩) = false ∧ art7_766_lid2_magOntbinden true (Datum.nr ⟨2026, 3, 2⟩) none (some (Datum.nr ⟨2026, 3, 2⟩)) true (Datum.nr ⟨2026, 3, 1⟩) = false := by decide +kernel

/-- Art. 7:767 (en 7:26 lid 4): het hoogste bedrag dat als zekerheid in depot bij een notaris kan worden bedongen: 10% van de prijs. -/
@[artikel "7:767", artikel "7:26" 4]
def tienProcentDepot (prijs : Nat) : Nat := prijs / 10

/-- Art. 7:767: hoeveel de opdrachtgever hoogstens moet hebben betaald: ongeveer wat overeenstemt met de voortgang van de bouw of met de waarde van wat aan hem is overgedragen. -/
@[artikel "7:767"]
def art7_767_verplichtTot (voortgang waardeOvergedragen : Nat) : Nat := max voortgang waardeOvergedragen

/-- Art. 7:767, slot: het te veel betaalde geldt als onverschuldigd betaald en is dus terug te vorderen (art. 6:203). -/
@[artikel "7:767", artikel "7:26" 4]
def teVeelBetaald (betaald verplicht : Nat) : Option PrestatieZonderRechtsgrond := art6_203_terugvordering (decide (betaald ≤ verplicht)) (.geldsom (betaald - verplicht))

/-- **Wie de aannemer vooruitbetaalt, kan het meerdere terugvragen.** Heeft de opdrachtgever € 120.000 betaald, terwijl de bouw op € 100.000 staat en er voor € 60.000 aan grond is geleverd, dan is € 20.000 te veel. -/
theorem art7_767_vooruit (v w : Nat) : teVeelBetaald 12000000 (art7_767_verplichtTot 10000000 6000000) = some (.geldsom 2000000) ∧ teVeelBetaald 12000000 (art7_767_verplichtTot 6000000 10000000) = some (.geldsom 2000000) ∧
    teVeelBetaald v (art7_767_verplichtTot v w) = none ∧ tienProcentDepot 30000000 = 3000000 := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  simp [teVeelBetaald, art7_767_verplichtTot, art6_203_terugvordering, Nat.le_max_left]

/-- Art. 7:767: een beding dat de opdrachtgever een bedrag in depot laat storten bij een notaris, of vervangende zekerheid laat stellen, mag niet hoger zijn dan 10% van de aanneemsom. `bedrag`: het bedongen bedrag. -/
@[artikel "7:767"]
def art7_767_depotBeding (bedrag aanneemsom : Nat) : Bool := decide (bedrag ≤ tienProcentDepot aanneemsom)

/-- **Een depot of zekerheid van meer dan tien procent van de aanneemsom kan niet worden bedongen.** Op een aanneemsom van € 300.000 is dat € 30.000; één cent meer mag niet. -/
theorem art7_767_depot : art7_767_depotBeding 3000000 30000000 = true ∧ art7_767_depotBeding 3000001 30000000 = false := by decide

/-- Art. 7:768 lid 1: wat de opdrachtgever op de laatste termijnen mag inhouden en bij een notaris in depot storten: hoogstens 5% van de aanneemsom. -/
@[artikel "7:768" 1]
def art7_768_depot (aanneemsom laatsteTermijnen : Nat) : Nat := min laatsteTermijnen (aanneemsom * 5 / 100)

/-- Art. 7:768 lid 2 en 3: de laatste dag van de termijn van twee of drie maanden na de oplevering, volgens de Algemene termijnenwet (`einddag`, art. 1–4 Atw). Valt de nominale dag op een zaterdag, zondag of feestdag, dan geldt de eerstvolgende dag die meetelt. `einddag` geeft voor een termijn in maanden altijd een dag (zie `art7_768_einddag_isSome`); de nominale dag is alleen het vangnet. -/
@[artikel "7:768" 2, artikel "7:768" 3]
def art7_768_einddag (opgeleverd : Dag) (n : Nat) : Dag :=
  (AlgemeneTermijnenwet.einddag opgeleverd (.maanden n)).getD (maandenLater opgeleverd n)

/-- De Atw geeft voor een termijn in maanden altijd een laatste dag, dus het vangnet van `art7_768_einddag` wordt nooit gebruikt. -/
theorem art7_768_einddag_isSome (opgeleverd : Dag) (n : Nat) : (AlgemeneTermijnenwet.einddag opgeleverd (.maanden n)).isSome = true := by
  simp [AlgemeneTermijnenwet.einddag, AlgemeneTermijnenwet.nominaleEinddag]

/-- Art. 7:768 lid 2: stelde de aannemer de opdrachtgever op tijd schriftelijk in de gelegenheid: niet eerder dan een maand, en uiterlijk twee maanden na de oplevering, waarbij die laatste dag volgens de Algemene termijnenwet wordt verschoven? -/
@[artikel "7:768" 2]
def art7_768_lid2_tijdig (opgeleverd brief : Dag) (schriftelijk : Bool) : Bool := schriftelijk && decide (maandenLater opgeleverd 1 ≤ brief) && decide (brief ≤ art7_768_einddag opgeleverd 2)

/-- Art. 7:768 lid 2, tweede zin: de aannemer stuurt een afschrift van die brief aan de notaris. `briefGestuurd`: de brief is gestuurd, tijdig of niet. Zonder afschrift kan de notaris niet uitbetalen na drie maanden (lid 3). -/
@[artikel "7:768" 2]
def art7_768_lid2_afschrift (briefGestuurd afschriftGestuurd : Bool) : Bool := !briefGestuurd || afschriftGestuurd

/-- **Een brief aan de opdrachtgever zonder afschrift aan de notaris voldoet niet aan lid 2.** -/
theorem art7_768_lid2_afschrift_stelling : art7_768_lid2_afschrift true false = false ∧ art7_768_lid2_afschrift true true = true ∧ art7_768_lid2_afschrift false false = true := by decide

/-- Of de opdrachtgever wil opschorten (art. 6:262), en tot welk bedrag het depot dan moet blijven (art. 7:768 lid 3). -/
@[artikel "7:768" 3]
inductive Depotwens where
  | nietOpschorten
  /-- Hij "wenst gebruik te maken" van die bevoegdheid. `gehandhaafd`: het bedrag dat hij de notaris noemde; `none`: nog geen bedrag genoemd. -/
  | opschorten (gehandhaafd : Option Nat)
  deriving DecidableEq, Repr

/-- Art. 7:768 lid 3: wat er na drie maanden vrijkomt. Zolang de opdrachtgever wil opschorten en nog geen bedrag noemde, niets. -/
@[artikel "7:768" 3]
def Depotwens.vrij (w : Depotwens) (depot : Nat) : Nat := match w with
  | .nietOpschorten => depot
  | .opschorten gehandhaafd => gehandhaafd.elim 0 (depot - ·)

/-- Wat er met het depot gebeurde (art. 7:768 lid 3 en 4). -/
@[artikel "7:768" 3, artikel "7:768" 4]
structure Bouwdepot where
  bedrag : Nat
  opgeleverd : Dag
  /-- Lid 3: de notaris ontving het afschrift van lid 2. -/
  afschriftOntvangen : Bool := false
  /-- Lid 3: wat de opdrachtgever aan de notaris meedeelde. -/
  wens : Depotwens := .nietOpschorten
  /-- Lid 4: tot dit bedrag, in totaal, stemt de opdrachtgever in met uitbetaling. -/
  toestemming : Nat := 0
  gelijkwaardigeZekerheid : Bool := false
  /-- Lid 4: een bindende uitspraak dat het depot niet (langer) gerechtvaardigd is. -/
  uitspraakTegenDepot : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:768 lid 3 en 4: wat de notaris op dag `d` aan de aannemer uitbetaalt. De drie maanden eindigen op de laatste dag van `art7_768_einddag` (Atw); pas de dag erna komt het bedrag vrij. -/
@[artikel "7:768" 3, artikel "7:768" 4]
def Bouwdepot.naarAannemer (b : Bouwdepot) (d : Dag) : Nat :=
  if b.gelijkwaardigeZekerheid || b.uitspraakTegenDepot then b.bedrag
  else max (min b.toestemming b.bedrag) (if b.afschriftOntvangen && decide (art7_768_einddag b.opgeleverd 3 < d) then b.wens.vrij b.bedrag else 0)

/-- Art. 7:768 lid 5: is de opdrachtgever schadevergoeding verschuldigd wegens de depotstorting of de gelijkwaardige zekerheid, dan is die de wettelijke rente (art. 6:119), maar over de eerste drie maanden na de oplevering niets, tot en met de laatste dag van die termijn volgens de Atw (`art7_768_einddag`). De regel rekent het bedrag uit voor wie die schade verschuldigd is; `voet` is de rentevoet per dag. `van` en `tot`: het tijdvak waarover zij wordt gevraagd. -/
@[artikel "7:768" 5]
def art7_768_lid5_rente (voet : Dag → Nat) (depot : Nat) (opgeleverd van tot : Dag) : Nat :=
  let vanaf := max van (art7_768_einddag opgeleverd 3 + 1)
  if tot ≤ vanaf then 0 else art6_119_rente voet depot vanaf tot

/-- **De laatste 5% mag drie maanden naar de notaris, en zonder brief van de aannemer langer.** Op een aanneemsom van € 300.000 is dat € 15.000. Opgeleverd op 2 maart 2026: de brief moet tussen 2 april en maandag 4 mei komen. De termijn van twee maanden loopt af op zaterdag 2 mei; de Atw schuift dat naar maandag 4 mei, dus een brief op zondag 3 mei is tijdig en een brief op dinsdag 5 mei niet. Vanaf 3 juni komt vrij wat de opdrachtgever niet tegenhoudt; wil hij opschorten maar noemt hij nog geen bedrag, dan komt er niets vrij. -/
theorem art7_768_vijfProcent : let o := Datum.nr ⟨2026, 3, 2⟩; let b : Bouwdepot := { bedrag := 1500000, opgeleverd := o, afschriftOntvangen := true, wens := .opschorten (some 400000) }
    art7_768_depot 30000000 5000000 = 1500000 ∧ art7_768_depot 30000000 1000000 = 1000000 ∧
    [Datum.mk 2026 4 1, ⟨2026, 4, 2⟩, ⟨2026, 5, 2⟩, ⟨2026, 5, 3⟩, ⟨2026, 5, 4⟩, ⟨2026, 5, 5⟩].map (fun x => art7_768_lid2_tijdig o x.nr true) = [false, true, true, true, true, false] ∧ art7_768_lid2_tijdig o (Datum.nr ⟨2026, 4, 2⟩) false = false ∧
    b.naarAannemer (Datum.nr ⟨2026, 6, 2⟩) = 0 ∧ b.naarAannemer (Datum.nr ⟨2026, 6, 3⟩) = 1100000 ∧ { b with afschriftOntvangen := false }.naarAannemer (Datum.nr ⟨2027, 6, 3⟩) = 0 ∧
    { b with wens := .opschorten none }.naarAannemer (Datum.nr ⟨2026, 6, 3⟩) = 0 ∧ { b with wens := .nietOpschorten }.naarAannemer (Datum.nr ⟨2026, 6, 3⟩) = 1500000 ∧
    { b with toestemming := 200000 }.naarAannemer o = 200000 ∧ { b with toestemming := 1300000 }.naarAannemer (Datum.nr ⟨2026, 6, 3⟩) = 1300000 ∧ { b with gelijkwaardigeZekerheid := true }.naarAannemer o = 1500000 ∧ { b with uitspraakTegenDepot := true }.naarAannemer o = 1500000 := by decide +kernel

/-- **Over de eerste drie maanden kost een depot de opdrachtgever niets**, ook niet als er geen enkel gebrek was. Bij een verzonnen rente van 4% kost € 15.000 over het jaar daarna € 600. -/
theorem art7_768_lid5_drieMaanden : let o := Datum.nr ⟨2026, 3, 2⟩; let voet : Dag → Nat := fun _ => 400
    art7_768_lid5_rente voet 1500000 o o (Datum.nr ⟨2026, 6, 3⟩) = 0 ∧ art7_768_lid5_rente voet 1500000 o o (Datum.nr ⟨2027, 6, 3⟩) = 60000 ∧
    art7_768_lid5_rente voet 1500000 o (Datum.nr ⟨2027, 6, 3⟩) (Datum.nr ⟨2028, 6, 3⟩) = 60000 := by decide +kernel

/-- **Eindigt de termijn van drie maanden op een zondag, dan schuift zij naar de maandag: het depot komt pas de dag erna vrij, en de rente begint de dag na de laatste dag.** Opgeleverd op 3 februari 2026: de drie maanden lopen af op zondag 3 mei, de laatste dag is maandag 4 mei. Met een verzonnen rente van 4% geeft het jaar van 5 mei 2026 tot 5 mei 2027 precies € 600; begon de rente al op 4 mei, dan was het meer. -/
theorem art7_768_drieMaandenAtw : let o := Datum.nr ⟨2026, 2, 3⟩; let b : Bouwdepot := { bedrag := 1500000, opgeleverd := o, afschriftOntvangen := true, wens := .opschorten (some 400000) }
    art7_768_einddag o 3 = Datum.nr ⟨2026, 5, 4⟩ ∧ b.naarAannemer (Datum.nr ⟨2026, 5, 4⟩) = 0 ∧ b.naarAannemer (Datum.nr ⟨2026, 5, 5⟩) = 1100000 ∧
    art7_768_lid5_rente (fun _ => 400) 1500000 o o (Datum.nr ⟨2026, 5, 5⟩) = 0 ∧ art7_768_lid5_rente (fun _ => 400) 1500000 o o (Datum.nr ⟨2027, 5, 5⟩) = 60000 := by decide +kernel

/-! ## Afdeling 2: de bouw van een woning voor een natuurlijk persoon, de regel van art. 7:769 -/

/-- Art. 7:769, eerste deel: van afdeling 2 kan niet ten nadele van de opdrachtgever worden afgeweken, behoudens bij een standaardregeling als bedoeld in art. 6:214. De feiten daarvoor zijn invoer, zoals bij art. 7:755. `tenNadele` gaat over een afwijking van deze afdeling. Het tweede deel, over art. 6:262, staat in `art7_769_opschorting`. -/
@[artikel "7:769"]
def art7_769_beding (afdeling tenNadele bedrijfOfBeroep soortEnSectorAangewezen commissieBenoemdEnBesluit goedgekeurd afgekondigdMetGoedkeuring : Bool) : Geldigheid :=
  if afdeling then halfdwingend tenNadele (art6_214_geldt bedrijfOfBeroep soortEnSectorAangewezen commissieBenoemdEnBesluit goedgekeurd afgekondigdMetGoedkeuring) else .geldig

/-- **Een woning die een natuurlijk persoon buiten beroep of bedrijf laat bouwen, beschermt art. 7:769: een ander beding dan in een standaardregeling mag niet ten nadele van hem.** Een beding dat de afdeling niet raakt, of dat de bescherming laat staan, is geldig. -/
theorem art7_769_beding_stelling : art7_769_beding (art7_765_afdeling ⟨.werk .stoffelijkWerk false .geen, .geld⟩ ⟨true, false⟩ true true) true false false false false false = .vernietigbaar ∧ art7_769_beding true true true true true true true = .geldig ∧ art7_769_beding false true false false false false false = .geldig ∧ art7_769_beding true false false false false false false = .geldig := by decide

/-- Art. 7:769, tweede deel: van art. 6:262 kan niet ten nadele van de opdrachtgever worden afgeweken, voor zover dat voor de toepassing van art. 7:768 nodig is, behoudens een standaardregeling als bedoeld in art. 6:214. `opschortingVoor768`: het beding sluit de bevoegdheid van art. 6:262 uit zoals art. 7:768 lid 2 en 3 die gebruiken. Buiten art. 7:768, of buiten deze afdeling, geldt dit deel niet. De bevoegdheid zelf, `Opschortingsgrond.magOpschorten`, staat in `Boek6/Schuldeisersverzuim.lean`. -/
@[artikel "7:769"]
def art7_769_opschorting (afdeling opschortingVoor768 tenNadele bedrijfOfBeroep soortEnSectorAangewezen commissieBenoemdEnBesluit goedgekeurd afgekondigdMetGoedkeuring : Bool) : Geldigheid :=
  if afdeling && opschortingVoor768 then halfdwingend tenNadele (art6_214_geldt bedrijfOfBeroep soortEnSectorAangewezen commissieBenoemdEnBesluit goedgekeurd afgekondigdMetGoedkeuring) else .geldig

/-- **Een beding dat de opdrachtgever de bevoegdheid van art. 6:262 ontneemt, zoals art. 7:768 die gebruikt, is vernietigbaar, tenzij het een standaardregeling is. Buiten art. 7:768, of buiten deze afdeling, is het geldig.** Zonder beding heeft hij die bevoegdheid. -/
theorem art7_769_opschorting_stelling : (Opschortingsgrond.nietNagekomen true false true).magOpschorten {} = true ∧
    art7_769_opschorting true true true false false false false false = .vernietigbaar ∧ art7_769_opschorting true false true false false false false false = .geldig ∧
    art7_769_opschorting false true true false false false false false = .geldig ∧ art7_769_opschorting true true true true true true true true = .geldig := by decide

end Wetgeving.BurgerlijkWetboek
