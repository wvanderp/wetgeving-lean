import Wetgeving.Europa.VerordeningEIDAS.H01.Handtekening
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Rechtsvormen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtshandelingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verjaring
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.AanbodEnAanvaarding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Overeenkomst

/-!
# Burgerlijk Wetboek Boek 7, titel 17, afdeling 1: verzekering, mededelingsplicht en polis (art. 7:925–7:933)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De rest van de afdeling (premie, tussenpersoon, opzegging, melding, verjaring en dwingend recht) staat in `VerzekeringUitkering.lean`. Voor de andere afdelingen van de titel: `Verzekering` (soort, persoonsverzekering, verzekeringnemer), `Verzekeringsrisico`,
`Uitkeringspositie.gerechtigde`, `Verzekeraarsmededeling.werktOp` en `Verzekeringsaanvraag.uitkering`.

**Geen regel.** Art. 7:933 lid 2 maakt regels bij algemene maatregel van bestuur mogelijk over elektronische mededelingen: in de eerste zin die van de verzekeraar, in de tweede zin die aan de verzekeraar. Of een mededeling van de verzekeraar aan die regels voldoet, is invoer.

**Herverzekering (7:927).** Een regel met een `Verzekering` als invoer toetst zelf of de titel geldt. De andere regels gaan over een verzekering waarvoor de titel geldt.

**Lezingen.**
1. *Geen zekerheid (7:925 lid 1).* Eén onzekerheid is genoeg: of, wanneer of hoeveel er wordt uitgekeerd, of hoe lang premie wordt betaald.
2. *Wiens kennis (7:928 lid 3).* "naar hij weet": de derde, zoals lid 2 "deze" zegt. Andere lezing: de verzekeringnemer.
3. *Zestien jaar (7:928 lid 3).* De leeftijd op de dag van het sluiten, want vóór het sluiten moet worden medegedeeld.
4. *Acht jaren (7:928 lid 5).* Een feit van precies acht jaar voor de dag van het sluiten telt nog mee. Elk feit telt met zijn eigen dag, ook een veroordeling. De termijn wordt teruggerekend en niet verschoven.
5. *Twee maanden (7:929).* De Algemene termijnenwet verschuift het einde naar de eerstvolgende werkdag (art. 1 lid 1 van die wet). De mededeling moet binnen de termijn werken, dus zijn ontvangen (3:37 lid 3), en niet voor de dag van de ontdekking. Begint de termijn na de laatste dag van een korte maand, dan telt de hele laatste maand mee: na ontdekking op 28 februari loopt zij tot en met 30 april (`termijnEindeMaanden`). Andere lezing: tot en met 28 april.
6. *Opzeggen zonder wijzen (7:929 lid 2).* De opzegging heeft een eigen termijn en vraagt geen mededeling volgens lid 1. Andere lezing: opzeggen is ook een gevolg dat de verzekeraar pas na die mededeling kan inroepen.
7. *Hogere premie en lagere som (7:930 lid 3).* Zou allebei zijn gebeurd, dan tellen beide verminderingen: pas dan is de uitkering naar evenredigheid. Andere lezing: één van de twee. Wij rekenen beide in één keer uit en ronden één keer naar beneden af op centen.
8. *Opzet en derden (7:930 lid 5).* Opzet van een derde raakt alleen zijn eigen uitkering, en opzet van de verzekeringnemer over de ene derde niet die van een andere derde. Een derde die niet onder 7:928 lid 2 of lid 3 valt, zoals een kind onder de zestien bij een persoonsverzekering, verliest door lid 5 niets; de leden 2 tot en met 4 gelden wel. Iemand die in lid 5 niet is genoemd, valt onder de leden 2 tot en met 4.
9. *Toonder, order en documenten (7:932 lid 3, tweede zin).* "Indien … en bij …" noemt twee gevallen; elk is genoeg. Andere lezing: beide zijn nodig.
10. *Laatste woonplaats (7:933 lid 1).* Een mededeling aan het laatst bekende adres werkt op de dag waarop zij daar aankwam, ook als de geadresseerde was verhuisd. Raakt zij onderweg zoek, dan helpt het adres niet.
11. *Per feit (7:929 lid 1).* De verzekeraar moet op elk verzwegen feit tijdig hebben gewezen; op een feit waarover hij zweeg, kan hij zich bij 7:930 niet beroepen. Andere lezing: één mededeling dat de plicht niet is nagekomen, is genoeg voor alle feiten.
12. *Onverplichte polis (7:932 lid 1).* Geeft de verzekeraar een elektronische polis af die hij niet hoefde af te geven, dan moet ook die een gekwalificeerde handtekening hebben: de tweede zin gaat over elke elektronische polis.

**Invoer.** Open normen zoals "behoort te kennen", "zo spoedig mogelijk" en "billijke vergoeding", en wat de verzekeraar bij kennis van de ware stand van zaken zou hebben gedaan.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater datumVan)
open AlgemeneTermijnenwet (verschuif)

/-! ## Wat verzekering is (art. 7:925–7:927) -/

/-- De prestatie van de verzekeraar (art. 7:926 lid 1): "Onder uitkering is begrepen een prestatie anders dan in geld." -/
@[artikel "7:926" 1]
inductive Verzekeringsprestatie where
  | geld (bedrag : Nat)
  /-- Bijvoorbeeld hulp, herstel of een begrafenis. -/
  | anders
  deriving DecidableEq, Repr

/-- Wat partijen afspreken, en wat bij het sluiten voor hen zeker is (art. 7:925 lid 1). -/
@[artikel "7:925" 1]
structure Verzekeringsafspraak where
  /-- "tegen het genot van premie" -/
  premie : Bool := true
  /-- De prestaties waartoe de verzekeraar zich verbindt: "een of meer uitkeringen". -/
  uitkeringen : List Verzekeringsprestatie := [.geld 100000]
  /-- Het staat vast dat er wordt uitgekeerd. -/
  zekerDat : Bool := false
  /-- Het staat vast wanneer. -/
  zekerWanneer : Bool := false
  /-- Het staat vast tot welk bedrag. -/
  zekerBedrag : Bool := false
  /-- Het staat vast hoe lang premie wordt betaald. -/
  zekerPremieduur : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:925 lid 1, eerste zin: is deze rechtshandeling een verzekering? Zij is een overeenkomst (6:213), tegen premie, met ten minste één uitkering en ten minste één onzekerheid (lezing 1). -/
@[artikel "7:925" 1, artikel "7:926" 1, artikel "6:213" 1]
def art7_925_verzekering (r : Rechtshandeling) (a : Verzekeringsafspraak) : Bool :=
  art6_213_overeenkomst r (!a.uitkeringen.isEmpty) && a.premie && !(a.zekerDat && a.zekerWanneer && a.zekerBedrag && a.zekerPremieduur)

/-- **Ook hulp in natura is een uitkering, en één onzekerheid is genoeg.** Bij een uitvaartverzekering staat vast dat er wordt uitgekeerd, maar niet wanneer. Staat alles vast, dan is het sparen. Zonder premie, zonder uitkering of zonder wederpartij is er geen verzekering. -/
theorem art7_925_lid1_onderdelen :
    let c : Rechtshandeling := { zijdigheid := .meerzijdig }
    let vast : Verzekeringsafspraak := { zekerDat := true, zekerWanneer := true, zekerBedrag := true, zekerPremieduur := true }
    art7_925_verzekering c {} = true ∧ art7_925_verzekering c { uitkeringen := [.anders] } = true ∧ art7_925_verzekering c { uitkeringen := [] } = false ∧ art7_925_verzekering c { premie := false } = false ∧
    art7_925_verzekering c vast = false ∧
    (∀ a ∈ [{ vast with zekerDat := false }, { vast with zekerWanneer := false }, { vast with zekerBedrag := false }, { vast with zekerPremieduur := false }], art7_925_verzekering c a = true) ∧
    art7_925_verzekering { zijdigheid := .eenzijdigGericht } {} = false := by decide

/-- **Een vereniging die zelf haar leden verzekert, is een onderlinge en geen coöperatie** (art. 2:53). Is wat zij met haar leden afspreekt geen verzekering volgens 7:925, dan is het andersom. -/
theorem art7_925_en_2_53 (r : Rechtshandeling) (a : Verzekeringsafspraak) :
    let b : Ledenbedrijf := { stoffelijkeBehoeften := true, overeenkomstenMetLeden := true, verzekering := art7_925_verzekering r a, bedrijf := .zelf }
    b.onderlingedoel = art7_925_verzekering r a ∧ b.cooperatiedoel = !art7_925_verzekering r a := by
  cases h : art7_925_verzekering r a <;> simp [Ledenbedrijf.onderlingedoel, Ledenbedrijf.cooperatiedoel]

/-- Art. 7:925 lid 1, slot: een verzekering is "hetzij schadeverzekering, hetzij sommenverzekering". De aansprakelijkheidsverzekering is een schadeverzekering waarvoor deze titel aparte regels geeft. -/
@[artikel "7:925" 1, artikel "7:935" 2, artikel "7:936" 4, artikel "7:942" 3]
inductive Verzekeringssoort where
  /-- Schadeverzekering (art. 7:944), anders dan tegen aansprakelijkheid. -/
  | schade
  /-- Schadeverzekering tegen aansprakelijkheid. `verplicht`: het is een verplichte verzekering. -/
  | aansprakelijkheid (verplicht : Bool)
  /-- Sommenverzekering (art. 7:964). -/
  | sommen
  deriving DecidableEq, Repr

/-- Is dit een schadeverzekering? -/
@[artikel "7:925" 1]
def Verzekeringssoort.isSchade : Verzekeringssoort → Bool
  | .schade | .aansprakelijkheid _ => true
  | .sommen => false

/-- Is dit een verzekering tegen aansprakelijkheid? -/
@[artikel "7:935" 2, artikel "7:942" 3]
def Verzekeringssoort.isAansprakelijkheid : Verzekeringssoort → Bool
  | .aansprakelijkheid _ => true
  | .schade | .sommen => false

/-- **Elke aansprakelijkheidsverzekering is een schadeverzekering, en geen schadeverzekering is een sommenverzekering.** -/
theorem art7_925_lid1_tweeSoorten (s : Verzekeringssoort) : (s.isSchade = true ↔ s ≠ .sommen) ∧ (s.isAansprakelijkheid = true → s.isSchade = true) ∧ Verzekeringssoort.schade.isAansprakelijkheid = false ∧ (∀ b, (Verzekeringssoort.aansprakelijkheid b).isAansprakelijkheid = true) := by
  refine ⟨?_, ?_, rfl, fun _ => rfl⟩ <;> cases s <;> simp [Verzekeringssoort.isSchade, Verzekeringssoort.isAansprakelijkheid]

/-- Een verzekering, met wat deze titel erover vraagt. -/
@[artikel "7:925" 1, artikel "7:925" 2, artikel "7:927"]
structure Verzekering where
  soort : Verzekeringssoort := .schade
  /-- Lid 2: zij "betreft … het leven of de gezondheid van een mens". -/
  levenOfGezondheid : Bool := false
  /-- De polis of een ander bewijsstuk is aan toonder of order gesteld. -/
  toonderOfOrder : Bool := false
  /-- Art. 7:927: een verzekeraar verzekert zijn eigen risico bij een andere verzekeraar. -/
  herverzekering : Bool := false
  /-- De verzekeringnemer: de wederpartij van de verzekeraar. `inBeroepOfBedrijf`: hij sluit de verzekering in de uitoefening van een beroep of bedrijf. -/
  nemer : Partij := ⟨true, false⟩
  deriving DecidableEq, Repr

/-- Art. 7:925 lid 2: een persoonsverzekering. Zij kan een schadeverzekering zijn (ziektekosten) of een sommenverzekering (leven). -/
@[artikel "7:925" 2]
def Verzekering.persoonsverzekering (v : Verzekering) : Bool := v.levenOfGezondheid

/-- Art. 7:927: geldt deze titel? Niet voor herverzekering. -/
@[artikel "7:927"]
def Verzekering.onderTitel (v : Verzekering) : Bool := !v.herverzekering

/-- **Persoonsverzekering is geen derde soort naast schade en sommen**: beide kunnen het zijn. Herverzekering valt buiten de titel, welke soort het ook is. -/
theorem art7_925_lid2_en_927 (s : Verzekeringssoort) (b : Bool) : ({ soort := s, levenOfGezondheid := b } : Verzekering).persoonsverzekering = b ∧ ({ soort := s, herverzekering := b } : Verzekering).onderTitel = !b := ⟨rfl, rfl⟩

/-- Hoe iemand tegenover een uitkering staat (art. 7:926 lid 2). -/
@[artikel "7:926" 2]
inductive Uitkeringspositie where
  /-- Hij heeft krachtens de verzekering recht op uitkering als het risico zich verwezenlijkt. -/
  | recht
  /-- Hij is aangewezen en kan dat recht door aanvaarding krijgen. -/
  | kanAanvaarden
  /-- Bijvoorbeeld een aangewezen derde die heeft geweigerd, of een buitenstaander. -/
  | geen
  deriving DecidableEq, Repr

/-- Art. 7:926 lid 2: is hij voor deze afdeling "de tot uitkering gerechtigde"? -/
@[artikel "7:926" 2]
def Uitkeringspositie.gerechtigde : Uitkeringspositie → Bool
  | .recht | .kanAanvaarden => true
  | .geen => false

/-- **Wie is aangewezen, telt al als gerechtigde voordat hij aanvaardt.** -/
theorem art7_926_lid2_aangewezen : [Uitkeringspositie.recht, .kanAanvaarden, .geen].map (·.gerechtigde) = [true, true, false] := rfl

/-- Het verzekerde risico in de tijd. -/
@[artikel "7:938" 1, artikel "7:938" 2, artikel "7:941" 1]
structure Verzekeringsrisico where
  /-- De eerste dag waarop de verzekeraar risico liep; `none`: nooit. -/
  gelopenVan : Option Dag := none
  /-- De laatste dag; `none`: hij loopt het nog. -/
  gelopenTot : Option Dag := none
  /-- De dag waarop het risico zich verwezenlijkte. -/
  verwezenlijktOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Liep de verzekeraar risico op een dag van `a` tot en met `b`? -/
@[artikel "7:938" 1, artikel "7:938" 2]
def Verzekeringsrisico.gelopenIn (r : Verzekeringsrisico) (a b : Dag) : Bool := r.gelopenVan.any fun van => decide (van ≤ b) && decide (a ≤ b) && r.gelopenTot.all (a ≤ ·)

/-- **Eén dag overlap is genoeg, en een lege periode telt niet.** -/
theorem verzekeringsrisico_grens : let r : Verzekeringsrisico := { gelopenVan := some 10, gelopenTot := some 20 }
    r.gelopenIn 1 10 = true ∧ r.gelopenIn 1 9 = false ∧ r.gelopenIn 20 30 = true ∧ r.gelopenIn 21 30 = false ∧ r.gelopenIn 15 14 = false ∧ r.gelopenIn 15 15 = true ∧ ({ r with gelopenTot := none }).gelopenIn 21 30 = true ∧ ({} : Verzekeringsrisico).gelopenIn 1 30 = false := by decide

/-! ## Mededelingen van de verzekeraar (art. 7:933) -/

/-- Een mededeling van de verzekeraar waartoe de titel of de overeenkomst aanleiding geeft (art. 7:933 lid 1 en 2). -/
@[artikel "7:933" 1, artikel "7:933" 2]
structure Verzekeraarsmededeling where
  vorm : Verklaringsvorm := .schriftelijk
  /-- Lid 2: langs elektronische weg verzonden volgens de regels van de algemene maatregel van bestuur. -/
  elektronischVolgensRegels : Bool := false
  bezorging : Bezorging
  /-- Zij kwam aan op de laatste woonplaats die de verzekeraar van de geadresseerde kende, maar die woonde daar niet meer. -/
  opLaatstBekendeWoonplaats : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:933 lid 1 en 2: de dag waarop de mededeling werkt. Zij moet schriftelijk zijn of elektronisch volgens de regels, en de geadresseerde hebben bereikt (3:37 lid 3), waarbij de laatst bekende woonplaats volstaat (lezing 10). -/
@[artikel "7:933" 1, artikel "7:933" 2, artikel "3:37" 2, artikel "3:37" 3]
def Verzekeraarsmededeling.werktOp (m : Verzekeraarsmededeling) : Option Dag :=
  if m.vorm.voldoet true || m.elektronischVolgensRegels then ({ m.bezorging with risicoGeadresseerde := m.bezorging.risicoGeadresseerde || m.opLaatstBekendeWoonplaats } : Bezorging).werktOp else none

/-- Een brief die op dag `d` aankomt: het uitgangspunt voor de voorbeelden. -/
def Verzekeraarsmededeling.brief (d : Dag) : Verzekeraarsmededeling := { bezorging := { bereikt := some d, zouBereikt := d } }

/-- **Bellen of mailen is voor de verzekeraar niet genoeg, tenzij de mail aan de regels voldoet.** Wie verhuist zonder het te melden, is gebonden aan de brief op zijn oude adres. Raakt de brief bij de post zoek, dan werkt hij niet. -/
theorem art7_933_lid1_schriftelijk (d : Dag) : let zoek : Bezorging := { bereikt := none, zouBereikt := d }
    (Verzekeraarsmededeling.brief d).werktOp = some d ∧ ({ Verzekeraarsmededeling.brief d with vorm := .mondeling }).werktOp = none ∧ ({ Verzekeraarsmededeling.brief d with vorm := .mondeling, elektronischVolgensRegels := true }).werktOp = some d ∧
    ({ bezorging := zoek, opLaatstBekendeWoonplaats := true } : Verzekeraarsmededeling).werktOp = some d ∧ ({ bezorging := zoek } : Verzekeraarsmededeling).werktOp = none ∧
    ({ bezorging := { zoek with risicoGeadresseerde := true } } : Verzekeraarsmededeling).werktOp = some d := by
  simp [Verzekeraarsmededeling.brief, Verzekeraarsmededeling.werktOp, Verklaringsvorm.voldoet, Bezorging.werktOp]

/-- Art. 7:933 lid 3 en 7:940 lid 7: mag de voordracht voor de algemene maatregel van bestuur op dag `voordracht` worden gedaan? Niet eerder dan vier weken nadat het ontwerp aan beide kamers is overgelegd. -/
@[artikel "7:933" 3, artikel "7:940" 7]
def art7_933_lid3_voordrachtMag (eersteKamer tweedeKamer voordracht : Dag) : Bool := decide (max eersteKamer tweedeKamer + 7 * 4 ≤ voordracht)

/-- **De vier weken lopen pas als beide kamers het ontwerp hebben.** -/
theorem art7_933_lid3_beideKamers : art7_933_lid3_voordrachtMag 10 10 38 = true ∧ art7_933_lid3_voordrachtMag 10 10 37 = false ∧ art7_933_lid3_voordrachtMag 10 15 42 = false ∧ art7_933_lid3_voordrachtMag 15 10 42 = false ∧ art7_933_lid3_voordrachtMag 10 15 43 = true := by decide

/-! ## Wat moet worden medegedeeld (art. 7:928) -/

/-- Wat iemand over een feit weet (art. 7:928 lid 1, 2 en 3). -/
@[artikel "7:928" 1, artikel "7:928" 2, artikel "7:928" 3]
structure Feitenkennis where
  kent : Bool := true
  behoortTeKennen : Bool := false
  /-- Hij weet dat de beslissing van de verzekeraar ervan afhangt of kan afhangen: of hij wil verzekeren, of op welke voorwaarden. -/
  weetBelang : Bool := true
  /-- Hij weet dat niet, maar behoort het te begrijpen. -/
  behoortBelangTeBegrijpen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:928 lid 1: hij kent het feit of behoort het te kennen, én weet of behoort te begrijpen dat het voor de verzekeraar telt. -/
@[artikel "7:928" 1, artikel "7:928" 2, artikel "7:928" 3]
def Feitenkennis.volstaat (k : Feitenkennis) : Bool := (k.kent || k.behoortTeKennen) && (k.weetBelang || k.behoortBelangTeBegrijpen)

/-- Een derde op wie een feit betrekking heeft (art. 7:928 lid 2 en 3). -/
@[artikel "7:928" 2, artikel "7:928" 3]
structure Verzekeringsderde where
  /-- Welke derde het is, als er meer zijn. -/
  nummer : Nat := 0
  /-- Lid 2: zijn belangen worden gedekt. -/
  belangGedekt : Bool := true
  /-- Lid 3: de verzekering betreft zijn risico. -/
  risicoVanHem : Bool := true
  /-- Hij is bij het aangaan van de verzekering bekend. -/
  bekend : Bool := true
  geboren : Datum
  kennis : Feitenkennis := {}
  deriving DecidableEq, Repr

/-- Is dit "de derde, bedoeld in artikel 928 lid 2 of lid 3"? Hij is bij het sluiten bekend. Bij een persoonsverzekering (lid 3) betreft zij zijn risico en is hij bij het sluiten zestien (lezing 3); anders (lid 2) is zijn belang gedekt. -/
@[artikel "7:928" 2, artikel "7:928" 3, artikel "7:930" 5]
def Verzekeringsderde.bedoeld (d : Verzekeringsderde) (v : Verzekering) (gesloten : Dag) : Bool :=
  d.bekend && (if v.persoonsverzekering then d.risicoVanHem && Datum.leeftijdBereikt d.geboren (datumVan gesloten) 16 else d.belangGedekt)

/-- Art. 7:928 lid 2 en 3: telt ook wat de derde zelf over dit feit weet? Alleen als hij de derde van lid 2 of lid 3 is. -/
@[artikel "7:928" 2, artikel "7:928" 3]
def Verzekeringsderde.kennisTelt (d : Verzekeringsderde) (v : Verzekering) (gesloten : Dag) : Bool := d.bedoeld v gesloten && d.kennis.volstaat

/-- Een feit over het strafrechtelijk verleden van de verzekeringnemer of een derde (art. 7:928 lid 5). -/
@[artikel "7:928" 5]
structure Strafverleden where
  voorgevallen : Dag
  /-- De verzekeraar stelde er "uitdrukkelijk een vraag" over. -/
  uitdrukkelijkGevraagd : Bool := true
  /-- "in niet voor misverstand vatbare termen" -/
  ondubbelzinnig : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:928 lid 5: moet dit feit uit het strafrechtelijk verleden worden medegedeeld? Het is niet ouder dan acht jaar (lezing 4) en er is duidelijk naar gevraagd. -/
@[artikel "7:928" 5]
def Strafverleden.telt (s : Strafverleden) (gesloten : Dag) : Bool := decide (s.voorgevallen ≤ gesloten) && decide (gesloten ≤ jarenLater s.voorgevallen 8) && s.uitdrukkelijkGevraagd && s.ondubbelzinnig

/-- Wat de verzekeraar over het feit vroeg, en wat er is geantwoord (art. 7:928 lid 4 en 6). -/
@[artikel "7:928" 4, artikel "7:928" 6]
inductive Vraagafloop where
  | nietGevraagd
  /-- De vraag is opengelaten. -/
  | nietBeantwoord
  /-- Een vraag in algemene termen. `onjuist`: het antwoord klopte niet; anders was het alleen onvolledig. -/
  | algemeen (onjuist : Bool)
  /-- Een op dit feit gerichte vraag, met een onjuist of onvolledig antwoord. -/
  | gericht
  deriving DecidableEq, Repr

/-- Een feit dat bij het sluiten speelde. -/
@[artikel "7:928" 1, artikel "7:928" 4, artikel "7:930" 2, artikel "7:930" 5]
structure Verzekeringsfeit where
  /-- Wat de verzekeringnemer ervan weet. -/
  kennis : Feitenkennis := {}
  /-- De derde die het feit betreft. -/
  derde : Option Verzekeringsderde := none
  /-- Lid 4: de verzekeraar kent het feit al. -/
  verzekeraarKent : Bool := false
  /-- Lid 4: hij behoort het te kennen. -/
  verzekeraarBehoortTeKennen : Bool := false
  /-- Lid 4: het feit zou niet tot een beslissing hebben geleid die voor de verzekeringnemer ongunstiger is. -/
  nietOngunstiger : Bool := false
  /-- Lid 4, slot: volgens art. 3 tot en met 6 van de Wet op de medische keuringen mag hiernaar geen onderzoek worden gedaan en niet worden gevraagd. Die wet heeft in deze bibliotheek nog geen map; daarom is dit invoer. -/
  keuringsverbod : Bool := false
  straf : Option Strafverleden := none
  vraag : Vraagafloop := .nietGevraagd
  /-- De dag waarop het feit juist en volledig aan de verzekeraar is medegedeeld. -/
  medegedeeldOp : Option Dag := none
  /-- De verzekeringnemer handelde met het opzet de verzekeraar te misleiden. -/
  opzetNemer : Bool := false
  /-- De derde deed dat. -/
  opzetDerde : Bool := false
  /-- Art. 7:930 lid 2: het feit is van belang voor de beoordeling van het risico, zoals dit zich heeft verwezenlijkt. -/
  vanBelangVoorRisico : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:928 lid 4, eerste en tweede zin: vervalt de plicht omdat de verzekeraar het feit al kent of behoort te kennen? Niet na een onjuist of onvolledig antwoord op een gerichte vraag. -/
@[artikel "7:928" 4]
def Verzekeringsfeit.alBekend (f : Verzekeringsfeit) : Bool := (f.verzekeraarKent || f.verzekeraarBehoortTeKennen) && f.vraag != .gericht

/-- Art. 7:928 lid 1 tot en met 5: valt dit feit onder de mededelingsplicht? -/
@[artikel "7:928" 1, artikel "7:928" 2, artikel "7:928" 3, artikel "7:928" 4, artikel "7:928" 5]
def Verzekeringsfeit.meeTeDelen (f : Verzekeringsfeit) (v : Verzekering) (gesloten : Dag) : Bool :=
  (f.kennis.volstaat || f.derde.any (·.kennisTelt v gesloten)) && !f.alBekend && !f.nietOngunstiger && !f.keuringsverbod && f.straf.all (·.telt gesloten)

/-- Art. 7:928 lid 6: staat de eigen vragenlijst van de verzekeraar in de weg aan een beroep op dit feit? Ja als er niet naar was gevraagd, de vraag openbleef of een algemene vraag onvolledig is beantwoord, tenzij er opzet tot misleiden was. -/
@[artikel "7:928" 6]
def Verzekeringsfeit.vragenlijstBelet (f : Verzekeringsfeit) (opVragenlijst : Bool) : Bool :=
  opVragenlijst && (f.vraag == .nietGevraagd || f.vraag == .nietBeantwoord || f.vraag == .algemeen false) && !(f.opzetNemer || f.opzetDerde)

/-- Hoe een verzekering tot stand kwam. -/
@[artikel "7:928" 1, artikel "7:928" 6]
structure Verzekeringsaanvraag where
  verzekering : Verzekering := {}
  gesloten : Dag
  /-- Lid 6: gesloten op de grondslag van een door de verzekeraar opgestelde vragenlijst. -/
  opVragenlijst : Bool := false
  feiten : List Verzekeringsfeit := []
  deriving DecidableEq, Repr

/-- Art. 7:928: de feiten waarvoor de mededelingsplicht niet is nagekomen en waarop de verzekeraar zich kan beroepen. De mededeling moet vóór het sluiten zijn gedaan; op de dag van het sluiten kan dat nog. -/
@[artikel "7:928" 1, artikel "7:928" 6, artikel "7:927"]
def Verzekeringsaanvraag.verzwegen (a : Verzekeringsaanvraag) : List Verzekeringsfeit :=
  if a.verzekering.onderTitel then a.feiten.filter fun f => f.meeTeDelen a.verzekering a.gesloten && !f.medegedeeldOp.any (· ≤ a.gesloten) && !f.vragenlijstBelet a.opVragenlijst else []

/-- Is aan de mededelingsplicht niet voldaan? -/
@[artikel "7:928" 1]
def Verzekeringsaanvraag.geschonden (a : Verzekeringsaanvraag) : Bool := !a.verzwegen.isEmpty

/-- Een aanvraag van 1 juni 2026 waarbij over één feit niets is gezegd. -/
def voorbeeldaanvraag (f : Verzekeringsfeit) (v : Verzekering := {}) (opVragenlijst : Bool := false) : Verzekeringsaanvraag := { verzekering := v, gesloten := Datum.nr ⟨2026, 6, 1⟩, opVragenlijst := opVragenlijst, feiten := [f] }

/-- **Zwijgen is alleen een schending als de verzekeringnemer het feit kende of hoorde te kennen én begreep of hoorde te begrijpen dat het telde.** Mededelen na het sluiten is te laat, en bij herverzekering geldt het artikel niet. -/
theorem art7_928_lid1_kennis : let g (k : Feitenkennis) := (voorbeeldaanvraag { kennis := k }).geschonden
    g {} = true ∧ g { kent := false } = false ∧ g { kent := false, behoortTeKennen := true } = true ∧ g { weetBelang := false } = false ∧ g { weetBelang := false, behoortBelangTeBegrijpen := true } = true ∧
    (voorbeeldaanvraag { medegedeeldOp := some (Datum.nr ⟨2026, 6, 1⟩) }).geschonden = false ∧ (voorbeeldaanvraag { medegedeeldOp := some (Datum.nr ⟨2026, 6, 2⟩) }).geschonden = true ∧
    (voorbeeldaanvraag {} { herverzekering := true }).geschonden = false := by decide +kernel

/-- **Wat alleen de verzekerde partner weet, telt mee; bij een persoonsverzekering pas vanaf zijn zestiende verjaardag.** Is de derde onbekend, dan telt zijn kennis niet. Bij een schadeverzekering gaat het erom of zijn belang is gedekt, bij een persoonsverzekering of het zijn risico is. -/
theorem art7_928_lid2_3_derde :
    let onwetend : Feitenkennis := { kent := false }
    let g (d : Verzekeringsderde) (persoon : Bool) := (voorbeeldaanvraag { kennis := onwetend, derde := some d } { levenOfGezondheid := persoon }).geschonden
    let zestien : Verzekeringsderde := { geboren := ⟨2010, 6, 1⟩ }
    let vijftien : Verzekeringsderde := { geboren := ⟨2010, 6, 2⟩ }
    g zestien true = true ∧ g vijftien true = false ∧ g vijftien false = true ∧ g { zestien with bekend := false } true = false ∧ g { zestien with bekend := false } false = false ∧
    g { zestien with belangGedekt := false } false = false ∧ g { zestien with belangGedekt := false } true = true ∧ g { zestien with risicoVanHem := false } true = false ∧ g { zestien with risicoVanHem := false } false = true ∧
    g { zestien with kennis := onwetend } true = false := by decide +kernel

/-- **Wat een ouder zelf over zijn kind weet, moet hij vertellen, hoe jong het kind ook is**: dat volgt al uit lid 1. Of een feit een derde betreft en wat die weet, maakt dan geen verschil; alleen de uitzonderingen van lid 4 en 5 blijven over. -/
theorem art7_928_lid1_kind (f : Verzekeringsfeit) (d : Option Verzekeringsderde) (v : Verzekering) (g : Dag) (h : f.kennis.volstaat = true) :
    ({ f with derde := d } : Verzekeringsfeit).meeTeDelen v g = (!f.alBekend && !f.nietOngunstiger && !f.keuringsverbod && f.straf.all (·.telt g)) ∧ ({ derde := d } : Verzekeringsfeit).meeTeDelen v g = true := by
  constructor
  · simp [Verzekeringsfeit.meeTeDelen, Verzekeringsfeit.alBekend, h]
  · simp [Verzekeringsfeit.meeTeDelen, Feitenkennis.volstaat, Verzekeringsfeit.alBekend]

/-- **Wat de verzekeraar al wist, hoeft niet, behalve na een verkeerd antwoord op een gerichte vraag.** Een feit dat niets had uitgemaakt en een feit dat bij een keuring verboden terrein is, hoeven nooit, ook niet na zo'n vraag. -/
theorem art7_928_lid4_uitzonderingen : let g (f : Verzekeringsfeit) := (voorbeeldaanvraag f).geschonden
    g { verzekeraarKent := true } = false ∧ g { verzekeraarBehoortTeKennen := true } = false ∧ g { verzekeraarKent := true, vraag := .gericht } = true ∧ g { verzekeraarBehoortTeKennen := true, vraag := .gericht } = true ∧
    g { verzekeraarKent := true, vraag := .algemeen true } = false ∧ g { nietOngunstiger := true, vraag := .gericht } = false ∧ g { keuringsverbod := true, vraag := .gericht } = false := by decide +kernel

/-- **Een oude veroordeling hoeft niet, en een recente alleen als er duidelijk naar is gevraagd.** Bij een verzekering van 1 juni 2026 telt een feit van 1 juni 2018 nog mee, een feit van 31 mei 2018 niet meer. -/
theorem art7_928_lid5_achtJaar : let g (s : Strafverleden) := (voorbeeldaanvraag { straf := some s, vraag := .gericht }).geschonden; let d := Datum.nr ⟨2018, 6, 1⟩
    g { voorgevallen := d } = true ∧ g { voorgevallen := d - 1 } = false ∧ g { voorgevallen := d, uitdrukkelijkGevraagd := false } = false ∧ g { voorgevallen := d, ondubbelzinnig := false } = false ∧
    g { voorgevallen := Datum.nr ⟨2026, 6, 1⟩ } = true ∧ g { voorgevallen := Datum.nr ⟨2026, 6, 2⟩ } = false := by decide +kernel

/-- **Een verzekeraar die zelf de vragen opstelt, kan niet klagen over wat hij niet vroeg of zag openstaan.** Ook een onvolledig antwoord op een vage vraag komt voor zijn rekening, een onjuist antwoord niet. Wie hem wilde misleiden, kan zich daar niet achter verschuilen. Zonder zo'n lijst geldt dit niet. -/
theorem art7_928_lid6_vragenlijst : let g (q : Vraagafloop) (lijst : Bool) := (voorbeeldaanvraag { vraag := q } {} lijst).geschonden; let vragen : List Vraagafloop := [.nietGevraagd, .nietBeantwoord, .algemeen false, .algemeen true, .gericht]
    vragen.map (g · true) = [false, false, false, true, true] ∧ vragen.map (g · false) = [true, true, true, true, true] ∧
    vragen.all (fun q => (voorbeeldaanvraag { vraag := q, opzetNemer := true } {} true).geschonden && (voorbeeldaanvraag { vraag := q, opzetDerde := true } {} true).geschonden) = true := by decide +kernel

/-! ## Twee maanden na de ontdekking (art. 7:929) -/

/-- De laatste dag van een termijn van twee maanden na dag `d` (lezing 5). -/
@[artikel "7:929" 1, artikel "7:929" 2, artikel "7:929" 3]
def art7_929_laatsteDag (d : Dag) : Dag := verschuif (termijnEindeMaanden d 2)

/-- Hoe de verzekeraar op de niet-nakoming wijst (art. 7:929 lid 1). -/
@[artikel "7:929" 1]
structure Verzwijgingsbrief where
  mededeling : Verzekeraarsmededeling
  /-- "onder vermelding van de mogelijke gevolgen" -/
  gevolgenVermeld : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:929 lid 1: de dag waarop de verzekeraar overeenkomstig dit lid heeft gehandeld; `none`: dat deed hij niet, voor de ontdekking of te laat. -/
@[artikel "7:929" 1]
def art7_929_lid1_gewezenOp (ontdekt : Dag) (brief : Option Verzwijgingsbrief) : Option Dag :=
  (brief.filter (·.gevolgenVermeld)).bind fun b => b.mededeling.werktOp.filter fun d => decide (ontdekt ≤ d) && decide (d ≤ art7_929_laatsteDag ontdekt)

/-- Art. 7:929 lid 1: kan de verzekeraar de gevolgen van de niet-nakoming inroepen? -/
@[artikel "7:929" 1]
def art7_929_lid1_inroepbaar (ontdekt : Dag) (brief : Option Verzwijgingsbrief) : Bool := (art7_929_lid1_gewezenOp ontdekt brief).isSome

/-- **Ontdekt op 15 januari 2026, dan moet de brief er uiterlijk maandag 16 maart zijn**, want 15 maart is een zondag. Zonder brief, met een telefoontje of zonder vermelding van de gevolgen kan de verzekeraar niets inroepen. -/
theorem art7_929_lid1_tweeMaanden : let ontdekt := Datum.nr ⟨2026, 1, 15⟩; let brief (d : Datum) : Verzwijgingsbrief := { mededeling := .brief d.nr }; let kan (b : Verzwijgingsbrief) := art7_929_lid1_inroepbaar ontdekt (some b)
    kan (brief ⟨2026, 3, 16⟩) = true ∧ kan (brief ⟨2026, 3, 17⟩) = false ∧ kan { brief ⟨2026, 3, 1⟩ with gevolgenVermeld := false } = false ∧
    kan { mededeling := { Verzekeraarsmededeling.brief (Datum.nr ⟨2026, 3, 1⟩) with vorm := .mondeling } } = false ∧ art7_929_lid1_inroepbaar ontdekt none = false := by decide +kernel

/-- Wat de verzekeraar bij kennis van de ware stand van zaken zou hebben gedaan (art. 7:929 lid 2 en 7:930 lid 3 en 4). Bedragen in centen. -/
@[artikel "7:929" 2, artikel "7:930" 3, artikel "7:930" 4]
structure WareStand where
  /-- Hij zou de verzekering hebben gesloten, al dan niet anders. -/
  zouSluiten : Bool := true
  /-- De bedongen premie. -/
  premie : Nat := 0
  /-- De premie die hij dan zou hebben bedongen. -/
  premieDan : Nat := 0
  /-- De verzekerde som. -/
  som : Nat := 0
  /-- De som waarvoor hij dan zou hebben verzekerd. -/
  somDan : Nat := 0
  /-- Lid 3, tweede zin: hij zou andere voorwaarden hebben gesteld, en volgens die voorwaarden is dit de uitkering. -/
  volgensAndereVoorwaarden : Option Nat := none
  deriving DecidableEq, Repr

/-- Waarom de verzekeraar met dadelijke ingang opzegt (art. 7:929 lid 2). -/
@[artikel "7:929" 2]
inductive Verzwijgingsgrond where
  /-- "dat de verzekeringnemer heeft gehandeld met het opzet hem te misleiden" -/
  | opzetNemer
  /-- "die bij kennis van de ware stand van zaken geen verzekering zou hebben gesloten" -/
  | zouNietSluiten
  deriving DecidableEq, Repr

/-- Art. 7:929 lid 2: is deze grond er? -/
@[artikel "7:929" 2]
def Verzwijgingsgrond.aanwezig (g : Verzwijgingsgrond) (a : Verzekeringsaanvraag) (w : WareStand) : Bool := match g with
  | .opzetNemer => a.verzwegen.any (·.opzetNemer)
  | .zouNietSluiten => a.geschonden && !w.zouSluiten

/-- Art. 7:929 lid 2: de dag waarop de verzekering door opzegging van de verzekeraar "met dadelijke ingang" eindigt; `none`: hij kan zo niet opzeggen. `ontdekt`: de dag waarop hij deze grond ontdekte. -/
@[artikel "7:929" 2]
def art7_929_lid2_eindigt (a : Verzekeringsaanvraag) (w : WareStand) (g : Verzwijgingsgrond) (ontdekt : Dag) (opzegging : Verzekeraarsmededeling) : Option Dag :=
  if g.aanwezig a w then opzegging.werktOp.filter (fun d => decide (ontdekt ≤ d) && decide (d ≤ art7_929_laatsteDag ontdekt)) else none

/-- **Had de verzekeraar alleen meer premie gevraagd, dan kan hij niet opzeggen.** Dat kan wel bij opzet van de verzekeringnemer, niet bij opzet van alleen de derde, en als hij helemaal niet had willen verzekeren. Na twee maanden is het te laat. -/
theorem art7_929_lid2_gronden :
    let ontdekt := Datum.nr ⟨2026, 1, 15⟩; let op := Verzekeraarsmededeling.brief (Datum.nr ⟨2026, 3, 16⟩); let teLaat := Verzekeraarsmededeling.brief (Datum.nr ⟨2026, 3, 17⟩)
    let duurder : WareStand := { premie := 100, premieDan := 150 }; let nooit : WareStand := { zouSluiten := false }
    let gewoon := voorbeeldaanvraag {}; let opzet := voorbeeldaanvraag { opzetNemer := true }
    art7_929_lid2_eindigt gewoon duurder .zouNietSluiten ontdekt op = none ∧ art7_929_lid2_eindigt gewoon nooit .zouNietSluiten ontdekt op = some (Datum.nr ⟨2026, 3, 16⟩) ∧ art7_929_lid2_eindigt gewoon nooit .zouNietSluiten ontdekt teLaat = none ∧
    art7_929_lid2_eindigt opzet duurder .opzetNemer ontdekt op = some (Datum.nr ⟨2026, 3, 16⟩) ∧ art7_929_lid2_eindigt gewoon nooit .opzetNemer ontdekt op = none ∧
    art7_929_lid2_eindigt (voorbeeldaanvraag { opzetDerde := true }) duurder .opzetNemer ontdekt op = none ∧
    art7_929_lid2_eindigt (voorbeeldaanvraag { medegedeeldOp := some 0 }) nooit .zouNietSluiten ontdekt op = none := by decide +kernel

/-- **De twee maanden zijn "na de ontdekking": een brief of opzegging van de dag ervoor telt niet.** Ontdekte de verzekeraar het op 28 februari 2026, dan heeft hij tot en met 30 april (lezing 5). -/
theorem art7_929_naOntdekking : let o := Datum.nr ⟨2026, 2, 28⟩; let e := Datum.nr ⟨2026, 4, 30⟩; let kan (d : Dag) := art7_929_lid1_inroepbaar o (some { mededeling := .brief d }); let eindigt (d : Dag) := art7_929_lid2_eindigt (voorbeeldaanvraag {}) { zouSluiten := false } .zouNietSluiten o (.brief d)
    [o - 1, o, e, e + 1].map kan = [false, true, true, false] ∧ [o - 1, o, e, e + 1].map eindigt = [none, some o, some e, none] := by decide +kernel

/-- Wat de verzekeringnemer beëindigt (art. 7:929 lid 3, tweede zin). -/
@[artikel "7:929" 3]
inductive Opzegomvang where
  | geheel
  /-- Alleen voor één persoon. `beroepBetreftHem`: het is zijn risico waarop het beroep op de niet-nakoming slaat. -/
  | alleenPersoon (beroepBetreftHem : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:929 lid 3: kan de verzekeringnemer op dag `op` met dadelijke ingang opzeggen? Binnen twee maanden nadat de verzekeraar volgens lid 1 handelde (`gewezen`, zie `art7_929_lid1_gewezenOp`) of zich bij de verwezenlijking van het risico op de niet-nakoming beriep (`beroep`). Alleen bij een persoonsverzekering kan hij de beëindiging tot één persoon beperken. -/
@[artikel "7:929" 3]
def art7_929_lid3_kanOpzeggen (v : Verzekering) (gewezen beroep : Option Dag) (op : Dag) (omvang : Opzegomvang := .geheel) : Bool :=
  v.onderTitel && [gewezen, beroep].any (fun m => m.any fun d => decide (d ≤ op) && decide (op ≤ art7_929_laatsteDag d)) && match omvang with
    | .geheel => true
    | .alleenPersoon beroepBetreftHem => v.persoonsverzekering && beroepBetreftHem

/-- **Na de brief heeft ook de verzekeringnemer twee maanden om weg te gaan, en na een later beroep opnieuw.** Uit een gezinspolis kan hij alleen degene halen over wie het gaat; bij een inboedelverzekering is dat er niet bij. -/
theorem art7_929_lid3_nemer : let b := Datum.nr ⟨2026, 1, 15⟩; let gezin : Verzekering := { levenOfGezondheid := true }; let e := Datum.nr ⟨2026, 3, 16⟩
    art7_929_lid3_kanOpzeggen {} (some b) none e = true ∧ art7_929_lid3_kanOpzeggen {} (some b) none (e + 1) = false ∧ art7_929_lid3_kanOpzeggen {} (some b) (some (e + 1)) (e + 1) = true ∧ art7_929_lid3_kanOpzeggen {} (some b) none (b - 1) = false ∧
    art7_929_lid3_kanOpzeggen {} none none b = false ∧ art7_929_lid3_kanOpzeggen { herverzekering := true } (some b) none b = false ∧
    art7_929_lid3_kanOpzeggen gezin (some b) none b (.alleenPersoon true) = true ∧ art7_929_lid3_kanOpzeggen gezin (some b) none b (.alleenPersoon false) = false ∧ art7_929_lid3_kanOpzeggen {} (some b) none b (.alleenPersoon true) = false := by decide +kernel

/-- **Een brief die te laat komt of de gevolgen niet noemt, opent ook voor de verzekeringnemer de twee maanden niet.** Zonder beroep van de verzekeraar bij de verwezenlijking van het risico kan hij dan niet met dadelijke ingang opzeggen. -/
theorem art7_929_lid1_en_3 (v : Verzekering) (ontdekt op : Dag) (brief : Option Verzwijgingsbrief) (o : Opzegomvang) (h : art7_929_lid1_inroepbaar ontdekt brief = false) :
    art7_929_lid3_kanOpzeggen v (art7_929_lid1_gewezenOp ontdekt brief) none op o = false := by
  have hn : art7_929_lid1_gewezenOp ontdekt brief = none := by simpa [art7_929_lid1_inroepbaar] using h
  simp [art7_929_lid3_kanOpzeggen, hn]

/-! ## Hoeveel de verzekeraar nog uitkeert (art. 7:930) -/

/-- Art. 7:930 lid 3: de uitkering volgens de andere voorwaarden, verminderd naar evenredigheid van de hogere premie en de lagere som (lezing 7). -/
@[artikel "7:930" 3]
def WareStand.verminderd (w : WareStand) (bedongen : Nat) : Nat :=
  let volgens := w.volgensAndereVoorwaarden.elim bedongen (min bedongen)
  let teller := (if w.premie < w.premieDan then w.premie else 1) * (if w.somDan < w.som then w.somDan else 1)
  let noemer := (if w.premie < w.premieDan then w.premieDan else 1) * (if w.somDan < w.som then w.som else 1)
  volgens * teller / noemer

/-- Aan wie wordt uitgekeerd (art. 7:930 lid 5). -/
@[artikel "7:930" 5]
inductive Uitkeringsontvanger where
  | nemer
  /-- De derde, bedoeld in art. 7:928 lid 2 of lid 3; `nummer`: welke (`Verzekeringsderde.nummer`). -/
  | derde (nummer : Nat := 0)
  /-- Iemand anders, zoals een begunstigde van wie belang noch risico is verzekerd. Lid 5 noemt hem niet. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 7:930 lid 5: krijgt deze ontvanger niets omdat is gehandeld met het opzet de verzekeraar te misleiden? De verzekeringnemer door zijn eigen opzet; een derde door het zijne, en door opzet van de verzekeringnemer bij een feit dat deze derde betreft. Het moet de derde van art. 7:928 lid 2 of lid 3 zijn (`Verzekeringsderde.bedoeld`, lezing 8). `inroepbaar`: op welke feiten de verzekeraar zich kan beroepen. -/
@[artikel "7:930" 5]
def Verzekeringsaanvraag.opzetTreft (a : Verzekeringsaanvraag) (inroepbaar : Verzekeringsfeit → Bool) : Uitkeringsontvanger → Bool
  | .nemer => (a.verzwegen.filter inroepbaar).any (·.opzetNemer)
  | .derde nummer => (a.verzwegen.filter inroepbaar).any fun f => (f.opzetDerde || f.opzetNemer) && f.derde.any fun d => d.nummer == nummer && d.bedoeld a.verzekering a.gesloten
  | .ander => false

/-- Art. 7:930 met 7:929 lid 1: het bedrag dat de verzekeraar moet uitkeren. `inroepbaar`: voor welke feiten hij op tijd op de niet-nakoming wees (`art7_929_lid1_inroepbaar`, lezing 11); alleen die tellen, en `w` zegt wat hij bij kennis van die feiten had gedaan. Zonder zo'n feit is het de bedongen uitkering. -/
@[artikel "7:930" 1, artikel "7:930" 2, artikel "7:930" 3, artikel "7:930" 4, artikel "7:930" 5, artikel "7:929" 1]
def Verzekeringsaanvraag.uitkering (a : Verzekeringsaanvraag) (w : WareStand) (inroepbaar : Verzekeringsfeit → Bool) (voor : Uitkeringsontvanger) (bedongen : Nat) : Nat :=
  let feiten := a.verzwegen.filter inroepbaar
  if feiten.isEmpty then bedongen
  else if !w.zouSluiten || a.opzetTreft inroepbaar voor then 0
  else if feiten.all (!·.vanBelangVoorRisico) then bedongen
  else w.verminderd bedongen

/-- **Wie te weinig premie betaalde, krijgt naar verhouding.** Bij een premie van 100 die 150 had moeten zijn, blijft van € 9.000 nog € 6.000 over; bij een som van 200 die 100 had moeten zijn, de helft; bij allebei een derde. Had de verzekeraar een eigen risico bedongen, dan gaat dat eraf. Was de premie juist lager geweest, dan verandert er niets. -/
theorem art7_930_lid3_evenredig : let u (w : WareStand) := (voorbeeldaanvraag {}).uitkering w (fun _ => true) .nemer 900000
    u { premie := 100, premieDan := 150 } = 600000 ∧ u { som := 200, somDan := 100 } = 450000 ∧ u { premie := 100, premieDan := 150, som := 200, somDan := 100 } = 300000 ∧
    u { volgensAndereVoorwaarden := some 850000 } = 850000 ∧ u { volgensAndereVoorwaarden := some 850000, premie := 1, premieDan := 2 } = 425000 ∧ u { volgensAndereVoorwaarden := some 950000 } = 900000 ∧
    u { premie := 150, premieDan := 100 } = 900000 ∧ u { som := 100, somDan := 200 } = 900000 ∧ u {} = 900000 := by decide +kernel

/-- **Verzwegen hartklachten kosten niets als het huis afbrandt, tenzij de verzekeraar met die kennis niet had verzekerd.** Dan komt er geen cent, ook al had het feit met de brand niets te maken. Staat daarnaast een feit open dat wel telde, dan volgt de vermindering. Wees de verzekeraar er niet op tijd op, dan betaalt hij alles. -/
theorem art7_930_lid2_4_belang : let los : Verzekeringsfeit := { vanBelangVoorRisico := false }; let duurder : WareStand := { premie := 1, premieDan := 2 }
    (voorbeeldaanvraag los).uitkering duurder (fun _ => true) .nemer 1000 = 1000 ∧ (voorbeeldaanvraag los).uitkering { zouSluiten := false } (fun _ => true) .nemer 1000 = 0 ∧
    ({ voorbeeldaanvraag los with feiten := [los, {}] }).uitkering duurder (fun _ => true) .nemer 1000 = 500 ∧ (voorbeeldaanvraag {}).uitkering duurder (fun _ => false) .nemer 1000 = 1000 ∧ (voorbeeldaanvraag {}).uitkering { zouSluiten := false } (fun _ => false) .nemer 1000 = 1000 ∧
    (voorbeeldaanvraag { nietOngunstiger := true }).uitkering duurder (fun _ => true) .nemer 1000 = 1000 := by decide +kernel

/-- **Wie liegt om een polis te krijgen, krijgt niets, ook niet naar verhouding en ook niet als de leugen er niet toe deed.** Loog de verzekeringnemer over de derde, dan krijgt ook die niets; loog hij over zichzelf, dan de derde wel. Loog alleen de derde, dan houdt de verzekeringnemer zijn recht. -/
theorem art7_930_lid5_opzet : let d : Verzekeringsderde := { geboren := ⟨1990, 1, 1⟩ }; let u (f : Verzekeringsfeit) := [Uitkeringsontvanger.nemer, .derde, .ander].map fun o => (voorbeeldaanvraag { f with vanBelangVoorRisico := false }).uitkering {} (fun _ => true) o 1000
    u { opzetNemer := true } = [0, 1000, 1000] ∧ u { opzetNemer := true, derde := some d } = [0, 0, 1000] ∧ u { opzetDerde := true, derde := some d } = [1000, 0, 1000] ∧ u { derde := some d } = [1000, 1000, 1000] := by decide +kernel

/-- **Eén opzettelijke leugen tussen andere verzwegen feiten is genoeg**, voor het verlies van de uitkering en voor de opzegging door de verzekeraar. -/
theorem art7_930_lid5_tweeFeiten : let d : Verzekeringsderde := { geboren := ⟨1990, 1, 1⟩ }; let a : Verzekeringsaanvraag := { voorbeeldaanvraag {} with feiten := [{}, { derde := some d, opzetNemer := true }] }
    a.uitkering {} (fun _ => true) .nemer 1000 = 0 ∧ a.uitkering {} (fun _ => true) .derde 1000 = 0 ∧ Verzwijgingsgrond.opzetNemer.aanwezig a {} = true := by decide +kernel

/-- **Een leugen over de ene derde kost een andere derde niets.** Loog de verzekeringnemer over A, of loog A zelf, dan houdt B zijn uitkering. -/
theorem art7_930_lid5_andereDerde : let a : Verzekeringsderde := { nummer := 1, geboren := ⟨1990, 1, 1⟩ }; let u (f : Verzekeringsfeit) := [Uitkeringsontvanger.derde 1, .derde 2].map fun o => (voorbeeldaanvraag { f with vanBelangVoorRisico := false }).uitkering {} (fun _ => true) o 1000
    u { opzetNemer := true, derde := some a } = [0, 1000] ∧ u { opzetDerde := true, derde := some a } = [0, 1000] := by decide +kernel

/-- **Liegt een ouder over zijn kind van elf, dan houdt het kind zijn uitkering; over een kind van zestien niet.** Lid 5 raakt alleen de derde van 7:928 lid 2 of lid 3: bij een persoonsverzekering moet hij zestien zijn en moet het zijn risico betreffen, bij een andere verzekering moet zijn belang zijn gedekt, en altijd moet hij bekend zijn. De verzekeringnemer zelf krijgt telkens niets. -/
theorem art7_930_lid5_bedoeldeDerde : let u (persoon : Bool) (d : Verzekeringsderde) := [Uitkeringsontvanger.nemer, .derde].map fun o => (voorbeeldaanvraag { opzetNemer := true, derde := some d, vanBelangVoorRisico := false } { levenOfGezondheid := persoon }).uitkering {} (fun _ => true) o 1000
    let zestien : Verzekeringsderde := { geboren := ⟨2010, 6, 1⟩ }; let elf : Verzekeringsderde := { geboren := ⟨2015, 1, 1⟩ }
    u true zestien = [0, 0] ∧ u true { geboren := ⟨2010, 6, 2⟩ } = [0, 1000] ∧ u true elf = [0, 1000] ∧ u false elf = [0, 0] ∧
    u true { zestien with bekend := false } = [0, 1000] ∧ u false { zestien with bekend := false } = [0, 1000] ∧ u true { zestien with risicoVanHem := false } = [0, 1000] ∧ u false { zestien with belangGedekt := false } = [0, 1000] ∧
    u true { zestien with belangGedekt := false } = [0, 0] ∧ u false { zestien with risicoVanHem := false } = [0, 0] := by decide +kernel

/-- **Er wordt één keer afgerond.** Had de premie 3 in plaats van 2 moeten zijn en de som 3 in plaats van 4, dan blijft van 100 cent precies de helft over, niet 49. -/
theorem art7_930_lid3_eenmaalAfronden : ({ premie := 2, premieDan := 3, som := 4, somDan := 3 } : WareStand).verminderd 100 = 50 ∧ 100 * 2 / 3 * 3 / 4 = 49 := by decide

/-- **De verzekeraar keert na verzwijging nooit meer uit dan was bedongen.** -/
theorem art7_930_nooitMeer (a : Verzekeringsaanvraag) (w : WareStand) (i : Verzekeringsfeit → Bool) (o : Uitkeringsontvanger) (b : Nat) : a.uitkering w i o b ≤ b := by
  have hv : w.volgensAndereVoorwaarden.elim b (min b) ≤ b := by cases w.volgensAndereVoorwaarden <;> simp [Nat.min_le_left]
  have h : w.verminderd b ≤ b := by
    simp only [WareStand.verminderd]
    refine Nat.le_trans (Nat.div_le_of_le_mul ?_) hv
    rw [Nat.mul_comm]
    refine Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) (Nat.le_refl _) <;> split <;> omega
  simp only [Verzekeringsaanvraag.uitkering]
  repeat' split
  all_goals first | exact Nat.le_refl _ | exact Nat.zero_le _ | exact h

/-- Art. 7:930 lid 4, tweede en derde zin: wat de verzekeringnemer nog betaalt als de verzekeraar met de ware kennis niet had verzekerd: (premie, vergoeding van kosten). Te goeder trouw is hij geen premie verschuldigd. De verzekeraar heeft recht op "een billijke vergoeding van de te zijnen laste gekomen kosten"; buiten dit geval niet. `inroepbaar`: zoals bij `uitkering`. -/
@[artikel "7:930" 4]
def Verzekeringsaanvraag.nogTeBetalen (a : Verzekeringsaanvraag) (w : WareStand) (inroepbaar : Verzekeringsfeit → Bool) (teGoederTrouw : Bool) (premie billijkeKosten : Nat) : Nat × Nat :=
  if a.verzwegen.any inroepbaar && !w.zouSluiten then (if teGoederTrouw then 0 else premie, billijkeKosten) else (premie, 0)

/-- **Geen dekking betekent voor wie te goeder trouw was ook geen premie, wel een redelijk deel van de kosten.** Wie niet te goeder trouw was, betaalt de premie gewoon. Alleen in dit geval: bij een hogere premie of zonder tijdige brief blijft de premie verschuldigd. -/
theorem art7_930_lid4_premie : let a := voorbeeldaanvraag {}; let nooit : WareStand := { zouSluiten := false }
    a.nogTeBetalen nooit (fun _ => true) true 500 40 = (0, 40) ∧ a.nogTeBetalen nooit (fun _ => true) false 500 40 = (500, 40) ∧ a.nogTeBetalen {} (fun _ => true) true 500 40 = (500, 0) ∧ a.nogTeBetalen nooit (fun _ => false) true 500 40 = (500, 0) ∧
    (voorbeeldaanvraag { keuringsverbod := true }).nogTeBetalen nooit (fun _ => true) true 500 40 = (500, 0) := by decide +kernel

/-- **De verzekeraar moet op elk verzwegen feit zelf op tijd wijzen.** Wees hij wel op een onschuldig feit maar niet op de leugen, dan kan hij zich op die leugen niet beroepen; wees hij op de leugen, dan hoeft hij niets uit te keren. Ook of er premie verschuldigd blijft, volgt uit de feiten waarop hij wees. -/
theorem art7_929_lid1_perFeit : let brief : Verzwijgingsbrief := { mededeling := .brief 110 }; let kan (leugen gewezen : Bool) (f : Verzekeringsfeit) := art7_929_lid1_inroepbaar 100 (if f.opzetNemer == leugen && gewezen then some brief else none)
    let a : Verzekeringsaanvraag := { voorbeeldaanvraag {} with feiten := [{ vanBelangVoorRisico := false }, { opzetNemer := true }] }; let duurder : WareStand := { premie := 1, premieDan := 2 }
    a.uitkering duurder (kan false true) .nemer 1000 = 1000 ∧ a.uitkering duurder (kan true true) .nemer 1000 = 0 ∧ a.uitkering duurder (kan true false) .nemer 1000 = 1000 ∧
    a.nogTeBetalen { zouSluiten := false } (kan true true) true 500 40 = (0, 40) ∧ a.nogTeBetalen { zouSluiten := false } (kan true false) true 500 40 = (500, 0) := by decide +kernel

/-! ## Geen vernietiging (art. 7:931) -/

/-- Art. 7:931: kan deze partij de verzekering wegens dit gebrek vernietigen? De verzekeraar kan zich niet beroepen op bedrog (3:44 lid 3) en dwaling (6:228). Andere gronden houdt hij, en de verzekeringnemer houdt ze allemaal. -/
@[artikel "7:931", artikel "3:44" 3, artikel "6:228" 1, artikel "7:927"]
def art7_931_kanVernietigen (v : Verzekering) (doorVerzekeraar : Bool) (g : Gebrek) : Bool :=
  g.gevolg .meerzijdig == .vernietigbaar && !(v.onderTitel && doorVerzekeraar && (g == .bedrog || g == .dwaling))

/-- **Opzettelijk verzwijgen is bedrog, en toch kan de verzekeraar de verzekering daarom niet vernietigen**; hij heeft de regels van 7:929 en 7:930. Hetzelfde geldt voor dwaling door verzwijging (6:228). De verzekeringnemer die zelf is misleid, kan het wel, en een herverzekeraar ook. Na bedreiging of misbruik van omstandigheden kan ook de verzekeraar vernietigen. -/
theorem art7_931_bedrogEnDwaling :
    (Wilsgebrekfeit.bedrogVerzwijging true true).gebrek = some .bedrog ∧ (OorzaakDwaling.verzwegen true).gevolg true false false = Gebrek.dwaling.gevolg .meerzijdig ∧
    [Gebrek.bedrog, .dwaling, .bedreiging, .misbruikVanOmstandigheden].map (art7_931_kanVernietigen {} true) = [false, false, true, true] ∧
    [Gebrek.bedrog, .dwaling, .bedreiging, .misbruikVanOmstandigheden].map (art7_931_kanVernietigen {} false) = [true, true, true, true] ∧
    [Gebrek.bedrog, .dwaling].map (art7_931_kanVernietigen { herverzekering := true } true) = [true, true] ∧ art7_931_kanVernietigen {} false .geenWil = false := by decide

vereist Zorgverzekeringswet art "9d" lid 6 voor art7_931_kanVernietigen omdat "een zorgverzekeraar kan wegens dwaling vernietigen als het CAK iemand verzekerde die niet verzekeringsplichtig was"

/-! ## De polis (art. 7:932) -/

/-- Hoe de polis is opgemaakt (art. 7:932 lid 1, tweede zin). -/
@[artikel "7:932" 1]
inductive Polisvorm where
  | geschrift
  /-- Op een andere wijze dan bij geschrift (art. 156a lid 1 Rv), ondertekend op dag `op`. -/
  | elektronisch (handtekening : VerordeningEIDAS.Handtekening) (op : Datum)
  deriving DecidableEq, Repr

/-- Art. 7:932 lid 1, tweede zin: een elektronische polis moet een handtekening hebben "als bedoeld in artikel 3, onderdeel 12" van de eIDAS-verordening: een gekwalificeerde. -/
@[artikel "7:932" 1]
def Polisvorm.geldig : Polisvorm → Bool
  | .geschrift => true
  | .elektronisch h op => h.gekwalificeerd op

vereist WetboekVanBurgerlijkeRechtsvordering art "156a" lid 1 voor Polisvorm omdat "wanneer een akte op een andere wijze dan bij geschrift is opgemaakt"

/-- De polis bij het sluiten of bij een wijziging (art. 7:932 lid 1 en 2). -/
@[artikel "7:932" 1, artikel "7:932" 2]
structure Polisafgifte where
  afgegeven : Bool := true
  zoSpoedigMogelijk : Bool := true
  /-- De overeenkomst of de wijziging is erin vastgelegd. -/
  legtVast : Bool := true
  vorm : Polisvorm := .geschrift
  /-- De aard van de overeenkomst rechtvaardigt afwijkend gebruik. -/
  aardRechtvaardigtAfwijking : Bool := false
  /-- De verzekeringnemer heeft bij afgifte geen belang. -/
  nemerZonderBelang : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:932 lid 1: heeft de verzekeraar gedaan wat hij moet? Alleen als de aard dat rechtvaardigt én de verzekeringnemer geen belang heeft, hoeft er geen polis te komen. Komt er toch een, dan moet haar vorm kloppen (lezing 12). -/
@[artikel "7:932" 1]
def Polisafgifte.voldoet (p : Polisafgifte) : Bool := (p.aardRechtvaardigtAfwijking && p.nemerZonderBelang && (!p.afgegeven || p.vorm.geldig)) || (p.afgegeven && p.zoSpoedigMogelijk && p.legtVast && p.vorm.geldig)

/-- Art. 7:932 lid 1 en 2: bij het sluiten en bij elke wijziging. -/
@[artikel "7:932" 1, artikel "7:932" 2]
def art7_932_nageleefd (sluiten : Polisafgifte) (wijzigingen : List Polisafgifte) : Bool := sluiten.voldoet && wijzigingen.all (·.voldoet)

/-- **Ook elke wijziging moet op papier of met een gekwalificeerde handtekening worden vastgelegd.** Een geavanceerde handtekening met een gewoon certificaat is niet genoeg. -/
theorem art7_932_lid1_2_polis :
    let met (c : VerordeningEIDAS.Certificaat) : Polisafgifte := { vorm := .elektronisch (VerordeningEIDAS.geavanceerdMet .bijlageII c) ⟨2026, 6, 1⟩ }
    art7_932_nageleefd {} [{}, {}] = true ∧ art7_932_nageleefd {} [{}, { afgegeven := false }] = false ∧ art7_932_nageleefd { afgegeven := false } [] = false ∧
    (met .bijlageI).voldoet = true ∧ (met .geenOfAnder).voldoet = false ∧
    ({ zoSpoedigMogelijk := false } : Polisafgifte).voldoet = false ∧ ({ legtVast := false } : Polisafgifte).voldoet = false ∧
    ({ afgegeven := false, aardRechtvaardigtAfwijking := true, nemerZonderBelang := true } : Polisafgifte).voldoet = true ∧ ({ afgegeven := false, aardRechtvaardigtAfwijking := true } : Polisafgifte).voldoet = false ∧
    ({ afgegeven := false, nemerZonderBelang := true } : Polisafgifte).voldoet = false := by decide

/-- **Ook een elektronische polis die niet hoefde, moet een gekwalificeerde handtekening hebben.** Helemaal geen polis is dan wel goed. -/
theorem art7_932_lid1_onverplicht : let p (c : VerordeningEIDAS.Certificaat) : Polisafgifte := { aardRechtvaardigtAfwijking := true, nemerZonderBelang := true, zoSpoedigMogelijk := false, vorm := .elektronisch (VerordeningEIDAS.geavanceerdMet .bijlageII c) ⟨2026, 6, 1⟩ }
    (p .geenOfAnder).voldoet = false ∧ (p .bijlageI).voldoet = true ∧ { p .geenOfAnder with afgegeven := false }.voldoet = true := by decide

/-- Art. 7:932 lid 3, eerste zin: moet de verzekeraar een nieuw bewijsstuk afgeven? Alleen voor een stuk dat hij zelf afgaf en dat verloren is, op verlangen en tegen vergoeding van de kosten. -/
@[artikel "7:932" 3]
def art7_932_lid3_nieuwStuk (doorHemAfgegeven verloren verlangd kostenVergoed : Bool) : Bool := doorHemAfgegeven && verloren && verlangd && kostenVergoed

/-- Art. 7:932 lid 3, tweede zin, ook voor 7:949: een bewijsstuk aan toonder of order, of een verzekering van zaken "die door middel van documenten plegen te worden verhandeld" (lezing 9). Herverzekering valt erbuiten. -/
@[artikel "7:932" 3, artikel "7:927"]
def art7_932_lid3_verhandelbaar (v : Verzekering) (zakenViaDocumenten : Bool) : Bool := v.onderTitel && (v.toonderOfOrder || zakenViaDocumenten)

/-- Art. 7:932 lid 3, tweede zin: kan de verzekeraar op dag `op` zekerheid verlangen voordat hij uitkeert aan de houder van een nieuw bewijsstuk? Zolang hij tot betaling kan worden gedwongen: tot de vordering is verjaard (`laatsteDag`, zie 7:942). -/
@[artikel "7:932" 3]
def art7_932_lid3_zekerheid (v : Verzekering) (zakenViaDocumenten nieuwStuk : Bool) (laatsteDag : Option Dag) (op : Dag) : Bool := art7_932_lid3_verhandelbaar v zakenViaDocumenten && nieuwStuk && !isVerjaard laatsteDag op

/-- **Voor een nieuw exemplaar van een toonderpolis mag de verzekeraar zekerheid vragen, tot niemand hem meer kan dwingen te betalen.** Duikt de oude polis daarna op, dan is de vordering verjaard. Bij een gewone polis op naam mag het niet. -/
theorem art7_932_lid3_verloren : let t : Verzekering := { toonderOfOrder := true }
    (∀ a b c d, art7_932_lid3_nieuwStuk a b c d = true ↔ a = true ∧ b = true ∧ c = true ∧ d = true) ∧
    art7_932_lid3_zekerheid t false true (some 100) 100 = true ∧ art7_932_lid3_zekerheid t false true (some 100) 101 = false ∧ art7_932_lid3_zekerheid t false true none 101 = true ∧ art7_932_lid3_zekerheid t false false (some 100) 100 = false ∧
    art7_932_lid3_zekerheid {} true true (some 100) 100 = true ∧ art7_932_lid3_zekerheid {} false true (some 100) 100 = false := by decide

/-- **Een herverzekeraar kan op grond van 7:932 geen zekerheid vragen**, ook niet bij een polis aan toonder. -/
theorem art7_932_lid3_en_927 (v : Verzekering) (z n : Bool) (l : Option Dag) (d : Dag) (h : v.herverzekering = true) : art7_932_lid3_zekerheid v z n l d = false := by
  simp [art7_932_lid3_zekerheid, art7_932_lid3_verhandelbaar, Verzekering.onderTitel, h]

/-- Art. 7:932 lid 3, derde zin: dekt een eerdere instemming met een elektronische akte (art. 156a lid 2 Rv) op dag `op` ook een nieuw bewijsstuk? "zolang zij niet is herroepen". -/
@[artikel "7:932" 3]
def art7_932_lid3_instemming (ingestemd herroepen : Option Dag) (op : Dag) : Bool := ingestemd.any (· ≤ op) && !herroepen.any (· ≤ op)

vereist WetboekVanBurgerlijkeRechtsvordering art "156a" lid 2 voor art7_932_lid3_instemming omdat "de instemming met een akte op een andere wijze dan bij geschrift"

/-- **Wie instemde met een digitale polis, krijgt ook het nieuwe exemplaar digitaal, tot hij zijn instemming herroept.** -/
theorem art7_932_lid3_digitaal : [4, 5, 9, 10].map (art7_932_lid3_instemming (some 5) (some 10)) = [false, true, true, false] ∧ art7_932_lid3_instemming (some 5) none 10 = true ∧ art7_932_lid3_instemming none none 10 = false := by decide

end Wetgeving.BurgerlijkWetboek
