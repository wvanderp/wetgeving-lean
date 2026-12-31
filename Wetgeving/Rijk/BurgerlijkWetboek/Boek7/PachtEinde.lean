import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.HuurEindeWoonruimte
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.PachtDuur
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.PachtPachter

/-!
# Burgerlijk Wetboek Boek 7, titel 5: opvolging en einde van de pacht (art. 7:363–7:377)

Bron: BWBR0005290, toestand 9 december 2026. Art. 7:375 is vervallen.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

7:395 tot en met 7:397 sluiten deze artikelen grotendeels uit; daarom vraagt elke regel een `Pachtregime`. 7:365 is alleen bij 7:397 uitgesloten, 7:376 en 7:377 alleen bij een klein perceel (7:395).

**Lezingen.**
1. *"onder e, eerste zinsnede" (7:363 lid 4 en 6).* Dat is het deel tot de puntkomma: algemene belangen van de landbouw worden geschaad. De drie gevallen erna tellen niet zelfstandig mee.
2. *Dag waartegen wordt opgezegd (7:366 en 7:367).* Dat is de eerste dag waarop er geen pacht meer is, zoals in `PachtDuur.lean`. De termijn van opzegging moet dan helemaal zijn verstreken.
3. *Na een afwijzing (7:369).* De overeenkomst loopt door. Bij een toewijzing eindigt zij op het vastgestelde tijdstip, maar niet voordat onherroepelijk is beslist, tenzij het vonnis uitvoerbaar bij voorraad is.
4. *Aanbod met een andere pachtprijs (7:370 lid 1 onder d).* Zo'n aanbod telt niet als redelijk aanbod. Andere lezing: alleen het deel over de prijs telt niet mee.
5. *Kort uitstel (7:371 lid 1).* De rechter bepaalt de termijn; de maand is het maximum. De Algemene termijnenwet verlengt haar niet.
6. *Algemeen belang (7:377 lid 1).* "wordt geacht" laat geen tegenbewijs toe: past het doel in een onherroepelijk omgevingsplan, dan is aan de eis voldaan.
7. *"het bepaalde in het tweede lid" (7:377 lid 6).* Lid 2 gaat over gedeeltelijke ontbinding en is door lid 5 niet uitgesloten. Bedoeld is lid 4, dat lid 5 buiten toepassing laat. Zo rekent de regel, en dan vervalt lid 5 helemaal, ook de fictie van
   de tweede zin. Andere lezing: alleen de verlenging telt weer mee.
8. *Duur bij onbepaalde tijd (7:377 lid 7).* Is geen duur afgesproken, dan rekent de regel met de duur van 7:325 lid 1, die het lid als maximum noemt.
9. *Medepachter (7:365).* Bij lid 1 en 2 wijst de rechter bij ernstige schade af. Lid 3 noemt geen maatstaf voor de beslissing; wij lezen daar ook de billijkheid. Andere lezing bij lid 3: de grond alleen is genoeg.
10. *Gedeeltelijke toewijzing (7:374).* "op grond van de billijkheid" hoort bij beide mogelijkheden, op verzoek en ambtshalve. Andere lezing: alleen bij ambtshalve.
11. *Natuurwaarden (7:376 lid 1 onder b).* "deze natuurwaarden" zijn de waarden die op het gepachte aanwezig zijn, ook als er geen beheersverplichting voor is vastgelegd. Andere lezing: alleen de waarden waarvoor dat wel is gedaan.
12. *Verlenging bij 7:322 (7:377 lid 7).* Dan wordt altijd aangenomen dat verlenging mogelijk was, ook bij een korte afgesproken duur. Is die duur bij de ontbinding al voorbij, dan loopt
   de pacht nog, want niemand kan haar opzeggen; de regel rekent dan met telkens zes jaar erbij, ook als lid 5 geldt. Een kans op verlenging telt bij
   lid 5 niet mee, maar dat de pacht nog loopt wel. De tekst zegt niet hoeveel. Andere lezing: alleen als lid 4 dat bij een tijdig ingezonden pacht ook zou doen.
13. *De fictie van 7:377 lid 5.* "geacht wordt telkens voor zes jaren te zijn verlengd" geldt naar de letter ook voor pacht onder 7:397, die anders niet wordt verlengd. Dan kan de pachter langer vergoed krijgen dan zonder lid 5.
14. *Duur bij 7:377 lid 4.* Is 7:325 uitgesloten (7:397), dan is er geen "in artikel 325 bedoelde duur" en telt een kans op verlenging niet mee. Andere lezing: een duur van zes jaar of langer is genoeg.

**Invoer.** Open normen (billijkheid, "goed pachter", dringend, redelijk), de beslissing van de rechter, en de hoogte van een schadeloosstelling.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Familie en vorm -/

/-- Wat iemand van een pachter of verpachter is. -/
@[artikel "7:363" 1, artikel "7:364" 1, artikel "7:370" 1, artikel "7:380" 1]
inductive Pachtrelatie where
  /-- Echtgenoot of geregistreerde partner. -/
  | partner
  | bloedverwant (v : Verwantschap)
  | aanverwant (v : Verwantschap)
  /-- Art. 7:314. -/
  | pleegkind (duurzaam onderhouden opgevoed : Bool)
  | medepachter
  | geen
  deriving DecidableEq, Repr

/-- Partner, bloed- of aanverwant in de rechte lijn, of pleegkind (art. 7:363 lid 1, 7:364 lid 1, 7:384 lid 5 en 7:398 lid 2). -/
@[artikel "7:363" 1, artikel "7:364" 1]
def Pachtrelatie.naaste : Pachtrelatie → Bool
  | .partner => true
  | .bloedverwant v | .aanverwant v => v.rechteLijn
  | .pleegkind d o g => art7_314_pleegkind d o g
  | .medepachter | .geen => false

/-- Partner, bloed- of aanverwant in de eerste graad, of pleegkind (art. 7:370 lid 1 onder b en 7:373 lid 2). -/
@[artikel "7:370" 1, artikel "7:373" 2]
def Pachtrelatie.eersteGraad : Pachtrelatie → Bool
  | .bloedverwant v | .aanverwant v => v.graad == 1
  | p => p.naaste

/-- Een kind, als voorbeeld. -/
def pachtkind : Pachtrelatie := .bloedverwant ⟨1, 0⟩

/-- **Een kleinkind kan opvolgen, maar de verpachter kan voor zijn kleinkind niet opzeggen.** Een broer kan geen van beide. -/
theorem Pachtrelatie.graden :
    pachtkind.naaste = true ∧ pachtkind.eersteGraad = true ∧ (Pachtrelatie.aanverwant ⟨1, 0⟩).eersteGraad = true ∧ (Pachtrelatie.bloedverwant ⟨2, 0⟩).naaste = true ∧ (Pachtrelatie.bloedverwant ⟨2, 0⟩).eersteGraad = false ∧
    (Pachtrelatie.bloedverwant ⟨1, 1⟩).naaste = false ∧ (Pachtrelatie.bloedverwant ⟨1, 1⟩).eersteGraad = false ∧ Pachtrelatie.partner.eersteGraad = true ∧ (Pachtrelatie.pleegkind true true true).eersteGraad = true ∧
    (Pachtrelatie.pleegkind true true false).naaste = false ∧ Pachtrelatie.medepachter.naaste = false ∧ Pachtrelatie.medepachter.eersteGraad = false ∧ Pachtrelatie.geen.naaste = false := by decide

/-- Hoe een bericht over de pacht is gedaan. -/
@[artikel "7:367" 2, artikel "7:369" 1]
inductive Pachtbericht where
  | exploot
  | aangetekendeBrief
  /-- Een gewone brief, e-mail of telefoontje. -/
  | anders
  deriving DecidableEq, Repr

/-- "bij exploot of bij aangetekende brief" -/
@[artikel "7:366" 2, artikel "7:367" 2, artikel "7:369" 1]
def Pachtbericht.formeel (b : Pachtbericht) : Bool := b != .anders

/-! ## Een ander in de plaats, of erbij (art. 7:363 en 7:364) -/

/-- Een vordering om een ander als pachter in de plaats te stellen (art. 7:363) of als medepachter aan te merken (art. 7:364). -/
@[artikel "7:363", artikel "7:364"]
structure Pachtopvolging where
  regime : Pachtregime := .gewoon
  /-- Art. 7:364: als medepachter; anders in de plaats van de pachter. -/
  alsMedepachter : Bool := false
  /-- Lid 2 van art. 7:363: de vordering komt van de verpachter, nadat de pachter er een deed. -/
  doorVerpachter : Bool := false
  naVorderingPachter : Bool := false
  /-- Lid 2: hij stelt anderen voor dan de pachter deed. -/
  andereDanPachter : Bool := true
  /-- Wat elke voorgestelde persoon van de pachter is. -/
  voorgesteld : List Pachtrelatie
  /-- Lid 3: het oordeel naar billijkheid. -/
  billijk : Bool := true
  /-- Lid 4: de feiten waarmee de grondkamer een nieuwe pachtovereenkomst zou toetsen, en of zij lid 2 van art. 7:319 zou toepassen. -/
  toets : Goedkeuringsvraag
  verleend : Bool := false
  /-- Lid 5: elk van de voorgestelden biedt voldoende waarborgen voor een behoorlijke bedrijfsvoering. -/
  waarborgen : Bool := true
  /-- Lid 6: de rechter wijzigt de overeenkomst op de punten die de goedkeuring verhinderen. -/
  rechterWijzigt : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:363 lid 1 en 2 en 7:364 lid 1: kan dit worden gevorderd? Een medepachter kan pachter worden, maar niet nog eens medepachter. De verpachter kan anderen voorstellen, maar alleen nadat de pachter vorderde. -/
@[artikel "7:363" 1, artikel "7:363" 2, artikel "7:364" 1]
def Pachtopvolging.ontvankelijk (p : Pachtopvolging) : Bool :=
  p.regime.geldt { artikel := if p.alsMedepachter then 364 else 363 } && !p.voorgesteld.isEmpty &&
    p.voorgesteld.all (fun v => v.naaste || (!p.alsMedepachter && v == .medepachter)) && (!p.doorVerpachter || (!p.alsMedepachter && p.naVorderingPachter && p.andereDanPachter))

/-- Art. 7:363 lid 4: zou de goedkeuring worden onthouden op grond van art. 7:319 lid 1 onder d of e, eerste zinsnede (lezing 1), met inachtneming van de leden 2 en 5 van dat artikel? -/
@[artikel "7:363" 4]
def Pachtopvolging.goedkeuringBelet (p : Pachtopvolging) : Bool :=
  (art7_319_lid1_d p.toets && !(p.verleend && Onderdeel319.d.lid2Mogelijk p.toets)) || (p.toets.schaadtAlgemeneBelangen && !(p.verleend && Onderdeel319.e.lid2Mogelijk p.toets))

/-- De uitkomst van de vordering. -/
@[artikel "7:363" 6]
inductive Opvolgingsbeslissing where
  | afgewezen
  /-- `gewijzigd`: met een wijziging van de overeenkomst volgens lid 6. -/
  | toegewezen (gewijzigd : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:363 lid 3 tot en met 6, en via art. 7:364 lid 2 ook voor de medepachter: wat de rechter beslist. `none`: de vordering kan niet worden gedaan. -/
@[artikel "7:363" 3, artikel "7:363" 4, artikel "7:363" 5, artikel "7:363" 6, artikel "7:364" 2]
def Pachtopvolging.beslissing (p : Pachtopvolging) : Option Opvolgingsbeslissing :=
  if !p.ontvankelijk then none
  else if !p.billijk || !p.waarborgen then some .afgewezen
  else if p.goedkeuringBelet then some (if p.rechterWijzigt then .toegewezen true else .afgewezen)
  else some (.toegewezen false)

/-- Art. 7:363 lid 7: de rechter kan voorwaarden stellen "in het belang van de verpachter". Werkt de toewijzing? Pas als elke voorwaarde is vervuld, en niet als de voorgestelde afzag (lid 8). -/
@[artikel "7:363" 7, artikel "7:364" 2]
def Opvolgingsbeslissing.werkt (b : Opvolgingsbeslissing) (voorwaardenVervuld : List Bool) (zagAf : Bool := false) : Bool := b != .afgewezen && !zagAf && voorwaardenVervuld.all id

/-- Art. 7:363 lid 8: kan de voorgestelde (mede)pachter nog afzien? Als de overeenkomst tegen zijn wil is gewijzigd, binnen een maand na de dag van het vonnis, met een aangetekende brief aan de verpachter. Doet hij dat, dan staat hem geen beroep open. -/
@[artikel "7:363" 8, artikel "7:364" 2]
def Opvolgingsbeslissing.zietAf (b : Opvolgingsbeslissing) (tegenZijnWil : Bool) (vonnis bericht : Dag) (vorm : Pachtbericht) : Bool :=
  b == .toegewezen true && tegenZijnWil && binnenPachtmaanden vonnis 1 bericht && vorm == .aangetekendeBrief

/-- Art. 7:363 lid 8, tweede zin: staat voor de voorgestelde (mede)pachter beroep open? Niet als hij afzag. -/
@[artikel "7:363" 8]
def beroepVoorgestelde (zagAf : Bool) : Bool := !zagAf

/-- Art. 7:363 lid 6, tweede zin, met art. 7:320 lid 2: de gewijzigde overeenkomst geldt als aangegaan en goedgekeurd, en de rechter regelt zo nodig de gevolgen. `punten`: wat is gewijzigd; dat kan alleen d of e zijn. -/
@[artikel "7:363" 6, artikel "7:320" 2]
def Opvolgingsbeslissing.alsGoedkeuring (b : Opvolgingsbeslissing) (punten : List Onderdeel319) : Option Goedkeuringsuitkomst := if b == .toegewezen true && !punten.isEmpty && punten.all (fun p => p == .d || p == .e) then some (.gewijzigd punten) else none

/-- **Wijzigt de rechter de pacht bij een opvolging, dan geldt zij als goedgekeurd en kan hij de gevolgen regelen.** -/
theorem art7_363_lid6_gevolgen : let u := (Opvolgingsbeslissing.toegewezen true).alsGoedkeuring [.e]
    u.map (·.geldtAlsGoedgekeurd) = some true ∧ u.map (·.gevolgenZoNodig) = some true ∧ (Opvolgingsbeslissing.toegewezen true).alsGoedkeuring [.a, .e] = none ∧ (Opvolgingsbeslissing.toegewezen true).alsGoedkeuring [] = none ∧ (Opvolgingsbeslissing.toegewezen false).alsGoedkeuring [.e] = none ∧ Opvolgingsbeslissing.afgewezen.alsGoedkeuring [.d] = none := by decide

/-- **De pachter kan zijn kind laten opvolgen, maar niet zijn broer.** Wie de landbouw in het gebied schaadt of het bedrijf niet kan leiden, wordt geen pachter, tenzij de rechter het eerste met een wijziging oplost. Dat het bedrijf klein is, telt
hier niet. -/
theorem art7_363_opvolgen :
    let v : Goedkeuringsvraag := { regime := .gewoon, hoogsteToegelaten := none }
    let p : Pachtopvolging := { voorgesteld := [pachtkind], toets := v }
    p.beslissing = some (.toegewezen false) ∧ { p with voorgesteld := [.bloedverwant ⟨1, 1⟩] }.beslissing = none ∧ { p with voorgesteld := [pachtkind, .geen] }.beslissing = none ∧ { p with voorgesteld := [] }.beslissing = none ∧
    { p with waarborgen := false }.beslissing = some .afgewezen ∧ { p with billijk := false }.beslissing = some .afgewezen ∧
    { p with toets := { v with schaadtAlgemeneBelangen := true } }.beslissing = some .afgewezen ∧ { p with toets := { v with schaadtAlgemeneBelangen := true }, rechterWijzigt := true }.beslissing = some (.toegewezen true) ∧
    { p with toets := { v with schaadtAlgemeneBelangen := true }, waarborgen := false, rechterWijzigt := true }.beslissing = some .afgewezen ∧
    { p with toets := { v with aangemerktAlsSchadelijk := true, arbeidskrachtOnbenut := true } }.beslissing = some (.toegewezen false) ∧
    { p with toets := { v with ruilOfPolder := true, minderDoelmatig := true } }.beslissing = some .afgewezen ∧
    { p with toets := { v with ruilOfPolder := true, minderDoelmatig := true, bijzondereOmstandigheden := true, weigeringOnredelijk := true }, verleend := true }.beslissing = some (.toegewezen false) ∧
    { p with toets := { v with schaadtAlgemeneBelangen := true, bijzondereOmstandigheden := true, weigeringOnredelijk := true }, verleend := true }.beslissing = some (.toegewezen false) ∧
    { p with toets := { v with ruilOfPolder := true, minderDoelmatig := true, bijzondereOmstandigheden := true, weigeringOnredelijk := true } }.beslissing = some .afgewezen ∧ { p with toets := { v with ruilOfPolder := true, minderDoelmatig := true }, verleend := true }.beslissing = some .afgewezen ∧
    { p with toets := { v with schaadtAlgemeneBelangen := true, bijzondereOmstandigheden := true, weigeringOnredelijk := true } }.beslissing = some .afgewezen ∧ { p with toets := { v with schaadtAlgemeneBelangen := true }, verleend := true }.beslissing = some .afgewezen ∧
    { p with toets := { v with ondoelmatigeVerkaveling := true, buitensporigeVerplichtingen := true } }.beslissing = some (.toegewezen false) ∧
    (Opvolgingsbeslissing.toegewezen false).werkt [true, false] = false ∧ (Opvolgingsbeslissing.toegewezen false).werkt [] = true ∧ Opvolgingsbeslissing.afgewezen.werkt [] = false := by decide

/-- **De verpachter mag een ander kind voorstellen, maar pas als de pachter zelf met een vordering kwam.** Medepachter kan iemand alleen op vordering van de pachter worden. Op los land van 7:395 tot en met 7:397 bestaat dit recht niet. -/
theorem art7_363_364_wie :
    let p : Pachtopvolging := { voorgesteld := [pachtkind], toets := { regime := .gewoon, hoogsteToegelaten := none } }
    { p with doorVerpachter := true }.ontvankelijk = false ∧ { p with doorVerpachter := true, naVorderingPachter := true }.ontvankelijk = true ∧ { p with doorVerpachter := true, naVorderingPachter := true, alsMedepachter := true }.ontvankelijk = false ∧
    { p with doorVerpachter := true, naVorderingPachter := true, andereDanPachter := false }.ontvankelijk = false ∧
    { p with voorgesteld := [.medepachter] }.ontvankelijk = true ∧ { p with voorgesteld := [.medepachter], alsMedepachter := true }.ontvankelijk = false ∧ { p with alsMedepachter := true }.ontvankelijk = true ∧
    (∀ r ∈ [({ klein := true } : Pachtregime), { teelt := true }, { hoogstensZes := true }, { langerDanZes := true }], { p with regime := r }.ontvankelijk = false ∧ { p with regime := r, alsMedepachter := true }.ontvankelijk = false) := by decide

/-- **Wie tegen zijn wil een gewijzigde pacht krijgt, heeft een maand om ervan af te zien.** Een gewone brief is niet genoeg, en zonder wijziging kan het niet. -/
theorem art7_363_lid8_afzien : let w := Datum.nr ⟨2026, 3, 2⟩; let b := Opvolgingsbeslissing.toegewezen true
    b.zietAf true w (Datum.nr ⟨2026, 4, 2⟩) .aangetekendeBrief = true ∧ b.zietAf true w (Datum.nr ⟨2026, 4, 3⟩) .aangetekendeBrief = false ∧ b.zietAf true w w .anders = false ∧ b.zietAf true w w .exploot = false ∧
    b.zietAf false w w .aangetekendeBrief = false ∧ b.werkt [] (b.zietAf true w w .aangetekendeBrief) = false ∧ beroepVoorgestelde (b.zietAf true w w .aangetekendeBrief) = false ∧ beroepVoorgestelde (b.zietAf true w w .anders) = true ∧ (Opvolgingsbeslissing.toegewezen false).zietAf true w w .aangetekendeBrief = false := by decide +kernel

/-! ## Een medepachter eruit (art. 7:365) -/

/-- Waarom een medepachter uit de pacht wordt ontslagen (art. 7:365). -/
@[artikel "7:365" 1, artikel "7:365" 2, artikel "7:365" 3]
inductive Medepachtontslag where
  /-- Lid 1: hij vraagt het zelf. `betrokken`: hij is nog persoonlijk betrokken bij de exploitatie. -/
  | eigenVerzoek (betrokken : Bool)
  /-- Lid 2: de verpachter vordert het. -/
  | doorVerpachter (betrokken : Bool)
  /-- Lid 3: een medepachter vordert het ontslag van de ander, omdat hun verhouding een gemeenschappelijke bedrijfsvoering ernstig bemoeilijkt. `naarBillijkheid`: het oordeel van de rechter. -/
  | onderlingeVerhouding (ernstigBemoeilijkt naarBillijkheid : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:365: wijst de rechter het ontslag toe? Bij lid 1 en 2 altijd als hij niet meer betrokken is, tenzij de belangen van de verpachter of van de medepachter daardoor ernstig worden geschaad. -/
@[artikel "7:365" 1, artikel "7:365" 2, artikel "7:365" 3]
def Medepachtontslag.toegewezen (r : Pachtregime) (verpachterErnstigGeschaad medepachterErnstigGeschaad : Bool) (m : Medepachtontslag) : Bool :=
  r.geldt { artikel := 365 } && match m with
    | .eigenVerzoek betrokken | .doorVerpachter betrokken => !betrokken && !verpachterErnstigGeschaad && !medepachterErnstigGeschaad
    | .onderlingeVerhouding ernstig billijk => ernstig && billijk

/-- **Wie niet meer meewerkt, kan uit de pacht, tenzij dat de ander ernstig schaadt.** Dit geldt ook bij een klein perceel en bij teeltpacht, maar niet onder 7:397. -/
theorem art7_365_ontslag :
    (∀ m ∈ [Medepachtontslag.eigenVerzoek, .doorVerpachter], (m false).toegewezen .gewoon false false = true ∧ (m true).toegewezen .gewoon false false = false ∧ (m false).toegewezen .gewoon true false = false ∧ (m false).toegewezen .gewoon false true = false ∧
      (m false).toegewezen { klein := true, teelt := true } false false = true ∧ (m false).toegewezen { hoogstensZes := true } false false = false ∧ (m false).toegewezen { langerDanZes := true } false false = false) ∧
    (Medepachtontslag.onderlingeVerhouding true true).toegewezen .gewoon true true = true ∧ (Medepachtontslag.onderlingeVerhouding false true).toegewezen .gewoon false false = false ∧ (Medepachtontslag.onderlingeVerhouding true false).toegewezen .gewoon false false = false := by
  refine ⟨?_, by decide⟩
  intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> decide

/-! ## Overlijden (art. 7:366) -/

/-- Een opzegging door de erfgenamen van de pachter (art. 7:366 lid 2). -/
@[artikel "7:366" 2]
structure Erfgenamenopzegging where
  overleden : Dag
  /-- De erfgenamen zijn bevoegd het gepachte aan een ander in gebruik te geven. -/
  mogenInGebruikGeven : Bool := false
  op : Dag
  tegen : Dag
  vorm : Pachtbericht := .aangetekendeBrief
  deriving DecidableEq, Repr

/-- Art. 7:366 lid 1: eindigt de pacht door de dood van de pachter of de verpachter? Nee. Is 7:366 uitgesloten, dan zegt 7:398 lid 1 hetzelfde voor 7:396 en 7:397; voor een klein perceel zegt deze titel niets (`none`). -/
@[artikel "7:366" 1, artikel "7:398" 1]
def eindigtDoorDood (r : Pachtregime) : Option Bool := if r.geldt { artikel := 366 } || r.teelt || r.hoogstensZes || r.langerDanZes then some false else none

/-- Art. 7:366 lid 2: is de opzegging van de erfgenamen goed? Zij mogen het gepachte niet aan een ander geven, zeggen op binnen zes maanden na het overlijden, met ten minste zes maanden termijn, bij exploot of aangetekende brief. -/
@[artikel "7:366" 2]
def Erfgenamenopzegging.goed (e : Erfgenamenopzegging) (r : Pachtregime) : Bool :=
  r.geldt { artikel := 366 } && !e.mogenInGebruikGeven && binnenPachtmaanden e.overleden 6 e.op && decide (termijnEindeMaanden e.op 6 < e.tegen) && e.vorm.formeel

/-- Art. 7:366 lid 3: moet de verpachter meewerken als de gezamenlijke erfgenamen de pacht aan een of meer van hen toedelen? Bij twee of meer erfgenamen, tenzij hij tegen een aangewezene redelijke bezwaren heeft. `aangewezen`: per persoon of
hij erfgenaam is, en of de verpachter redelijke bezwaren heeft. -/
@[artikel "7:366" 3]
def art7_366_lid3_meewerken (r : Pachtregime) (erfgenamen : Nat) (doorGezamenlijke : Bool) (aangewezen : List (Bool × Bool)) : Bool :=
  r.geldt { artikel := 366 } && decide (2 ≤ erfgenamen) && doorGezamenlijke && !aangewezen.isEmpty && aangewezen.all fun (erfgenaam, bezwaar) => erfgenaam && !bezwaar

/-- **De pacht gaat na een overlijden door, en de erfgenamen hebben een half jaar om op te zeggen.** Een dag te laat, een te korte termijn of een gewone brief werkt niet. -/
theorem art7_366_erfgenamen : let g := Pachtregime.gewoon
    let e : Erfgenamenopzegging := { overleden := Datum.nr ⟨2026, 3, 1⟩, op := Datum.nr ⟨2026, 9, 1⟩, tegen := Datum.nr ⟨2027, 3, 2⟩ }
    eindigtDoorDood g = some false ∧ eindigtDoorDood { klein := true } = none ∧ (∀ r ∈ [({ teelt := true } : Pachtregime), { hoogstensZes := true }, { langerDanZes := true }], eindigtDoorDood r = some false ∧ e.goed r = false) ∧
    e.goed g = true ∧ { e with op := Datum.nr ⟨2026, 9, 2⟩, tegen := Datum.nr ⟨2028, 1, 1⟩ }.goed g = false ∧ { e with tegen := Datum.nr ⟨2027, 3, 1⟩ }.goed g = false ∧ { e with vorm := .anders }.goed g = false ∧ { e with vorm := .exploot }.goed g = true ∧
    { e with mogenInGebruikGeven := true }.goed g = false ∧
    art7_366_lid3_meewerken g 2 true [(true, false)] = true ∧ art7_366_lid3_meewerken g 2 true [(false, false)] = false ∧ art7_366_lid3_meewerken g 2 true [] = false ∧ art7_366_lid3_meewerken g 1 true [(true, false)] = false ∧ art7_366_lid3_meewerken g 3 true [(true, false), (true, true)] = false ∧ art7_366_lid3_meewerken g 2 false [(true, false)] = false ∧
    art7_366_lid3_meewerken { klein := true } 2 true [(true, false)] = false := by decide +kernel

/-! ## De gronden (art. 7:370, 7:371 en 7:391 lid 2) -/

/-- Een aanbod voor een nieuwe pachtovereenkomst (art. 7:370 lid 1 onder d en 7:371 lid 2). -/
@[artikel "7:370" 1, artikel "7:371" 2]
structure Pachtaanbod where
  redelijk : Bool := true
  /-- Het houdt een wijziging van de pachtprijs in. -/
  wijzigtPrijs : Bool := false
  goed : Pachtgoed := { land := true, landbouw := true }
  /-- De aangeboden duur in maanden; `none`: de wettelijke. -/
  maanden : Option Nat := none
  /-- Bij een kortere duur: de bijzondere omstandigheden, en of de algemene belangen van de landbouw worden geschaad. -/
  omstandigheden : Korteduur := {}
  schaadtLandbouw : Bool := false
  /-- De rechter vermeldt in dat geval de reden (art. 7:325 lid 4, tweede zin). -/
  redenVermeld : Bool := true
  /-- De dag waarop de pachter het aanbod alsnog aanvaardde. -/
  aanvaard : Option Dag := none
  deriving DecidableEq, Repr

/-- Is het aanbod voor een kortere duur dan die van art. 7:325 lid 1? -/
@[artikel "7:371" 2]
def Pachtaanbod.korter (a : Pachtaanbod) : Bool := a.maanden.any fun m => (art7_325_lid1_minimumMaanden .gewoon a.goed).any (decide <| m < ·)

/-- Art. 7:371 lid 2: kan de rechter het aanbod als redelijk aanmerken? Bij een kortere duur alleen om bijzondere omstandigheden en zonder schade voor de landbouw; beperkingen van derden tellen niet, en hij vermeldt de reden (art. 7:325 lid 4). -/
@[artikel "7:370" 1, artikel "7:371" 2]
def Pachtaanbod.telt (a : Pachtaanbod) : Bool :=
  a.redelijk && !a.wijzigtPrijs && (!a.korter || art7_325_lid4_beschikkingVoldoet .gewoon a.omstandigheden a.schaadtLandbouw a.redenVermeld true)

/-- Waarvoor de verpachter het verpachte zelf wil gebruiken (art. 7:370 lid 1 onder b). -/
@[artikel "7:370" 1, artikel "7:370" 2]
structure Eigenpachtgebruik where
  /-- `none`: de verpachter zelf; anders de relatie van degene die het gaat gebruiken. -/
  voor : Option Pachtrelatie := none
  /-- Hij maakt aannemelijk dat hij het in gebruik wil nemen. -/
  aannemelijk : Bool := true
  duurzaam : Bool := true
  dringendNodig : Bool := true
  /-- Lid 2: het gaat om vervreemding; dat is geen duurzaam gebruik. -/
  vervreemding : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:370 lid 1 onder b en lid 2: is aan deze grond voldaan? -/
@[artikel "7:370" 1, artikel "7:370" 2]
def Eigenpachtgebruik.voldoet (e : Eigenpachtgebruik) : Bool := e.voor.all (·.eersteGraad) && e.aannemelijk && e.duurzaam && e.dringendNodig && !e.vervreemding

/-- Wat de verpachter met het verpachte wil buiten de landbouw (art. 7:377 lid 1). -/
@[artikel "7:377" 1]
structure Nietlandbouwdoel where
  /-- Hij wil het verpachte of een deel ervan voor niet tot de landbouw betrekkelijke doeleinden bestemmen. -/
  wilBestemmen : Bool := true
  /-- Die bestemming is in overeenstemming met het algemeen belang. -/
  algemeenBelang : Bool := false
  /-- Zij past in een omgevingsplan; `onherroepelijk`: dat plan staat vast. -/
  inOmgevingsplan : Bool := false
  onherroepelijk : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:377 lid 1: ontbindt de rechter op deze grond (lezing 6)? -/
@[artikel "7:377" 1]
def Nietlandbouwdoel.voldoet (n : Nietlandbouwdoel) : Bool := n.wilBestemmen && (n.algemeenBelang || (n.inOmgevingsplan && n.onherroepelijk))

/-- Waarop de verpachter opzegt (art. 7:370 lid 1 en 7:391 lid 2). -/
@[artikel "7:370" 1, artikel "7:391" 2]
inductive Pachtgrond where
  /-- a: de bedrijfsvoering was niet die van een goed pachter, of hij is anderszins ernstig tekortgeschoten. -/
  | slechtPachter (nietGoedPachter ernstigTekort : Bool)
  /-- b -/
  | eigenGebruik (e : Eigenpachtgebruik)
  /-- c: de belangen van de verpachter bij beëindiging wegen zwaarder dan die van de pachter bij verlenging. -/
  | belangen (voordeelVerpachter : Bool)
  /-- d: de pachter stemt niet toe in een redelijk aanbod. -/
  | aanbod (a : Pachtaanbod)
  /-- e: aan de gronden voor algehele ontbinding van art. 7:377 is voldaan. `geheel`: het gaat om het hele verpachte. -/
  | bestemming (n : Nietlandbouwdoel) (geheel : Bool)
  /-- Art. 7:391 lid 2: natuurbeheer waarmee verdere verpachting niet te verenigen is. `reservaatpacht`: art. 7:389 is toegepast. -/
  | natuurbeheer (reservaatpacht onverenigbaar : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:371 lid 1: is het aanbod nog op tijd aanvaard? De rechter kan daarvoor een termijn geven van hoogstens een maand (`gegund`: de laatste dag die hij bepaalde; lezing 5). -/
@[artikel "7:371" 1]
def Pachtaanbod.alsnogAanvaard (a : Pachtaanbod) (uitspraak gegund : Dag) : Bool := a.aanvaard.any fun d => decide (d ≤ min gegund (termijnEindeMaanden uitspraak 1))

/-- Art. 7:370 en 7:391 lid 2: kan de rechter op deze grond toewijzen? -/
@[artikel "7:370" 1, artikel "7:391" 2]
def Pachtgrond.voldoet (uitspraak gegund : Dag) : Pachtgrond → Bool
  | .slechtPachter nietGoed ernstig => nietGoed || ernstig
  | .eigenGebruik e => e.voldoet
  | .belangen v => v
  | .aanbod a => a.telt && !a.alsnogAanvaard uitspraak gegund
  | .bestemming n geheel => n.voldoet && geheel
  | .natuurbeheer reservaat onverenigbaar => reservaat && onverenigbaar

/-- **De verpachter kan opzeggen voor zichzelf of zijn kind, maar niet om te verkopen en niet voor zijn kleinkind.** Hij moet het dringend nodig hebben en het blijvend gaan gebruiken. -/
theorem art7_370_lid1_b_eigenGebruik (u g : Dag) :
    (Pachtgrond.eigenGebruik {}).voldoet u g = true ∧ (Pachtgrond.eigenGebruik { voor := some pachtkind }).voldoet u g = true ∧ (Pachtgrond.eigenGebruik { voor := some (.bloedverwant ⟨2, 0⟩) }).voldoet u g = false ∧
    (Pachtgrond.eigenGebruik { vervreemding := true }).voldoet u g = false ∧ (Pachtgrond.eigenGebruik { dringendNodig := false }).voldoet u g = false ∧ (Pachtgrond.eigenGebruik { duurzaam := false }).voldoet u g = false ∧
    (Pachtgrond.eigenGebruik { aannemelijk := false }).voldoet u g = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **De andere gronden.** Slecht pachterschap, een belangenafweging, een niet-landbouwdoel voor het geheel dat in een vast omgevingsplan past of het algemeen belang dient, en bij reservaatpacht natuurbeheer. -/
theorem art7_370_gronden (u g : Dag) :
    (Pachtgrond.slechtPachter true false).voldoet u g = true ∧ (Pachtgrond.slechtPachter false true).voldoet u g = true ∧ (Pachtgrond.slechtPachter false false).voldoet u g = false ∧
    (Pachtgrond.belangen true).voldoet u g = true ∧ (Pachtgrond.belangen false).voldoet u g = false ∧
    (Pachtgrond.bestemming { algemeenBelang := true } true).voldoet u g = true ∧ (Pachtgrond.bestemming { inOmgevingsplan := true, onherroepelijk := true } true).voldoet u g = true ∧ (Pachtgrond.bestemming { inOmgevingsplan := true } true).voldoet u g = false ∧
    (Pachtgrond.bestemming { onherroepelijk := true } true).voldoet u g = false ∧ (Pachtgrond.bestemming { algemeenBelang := true, wilBestemmen := false } true).voldoet u g = false ∧ (Pachtgrond.bestemming { algemeenBelang := true } false).voldoet u g = false ∧
    (Pachtgrond.natuurbeheer true true).voldoet u g = true ∧ (Pachtgrond.natuurbeheer false true).voldoet u g = false ∧ (Pachtgrond.natuurbeheer true false).voldoet u g = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Een aanbod met een hogere pachtprijs hoeft de pachter niet aan te nemen.** Een kortere duur alleen bij bijzondere omstandigheden, en een beperking die een ander de verpachter oplegde, is dat niet. Neemt de pachter het binnen de termijn van de rechter
alsnog aan, dan vervalt de grond; langer dan een maand kan die termijn niet zijn. -/
theorem art7_370_371_aanbod : let u := Datum.nr ⟨2026, 3, 2⟩; let g := Datum.nr ⟨2026, 6, 1⟩
    (Pachtgrond.aanbod {}).voldoet u g = true ∧ (Pachtgrond.aanbod { wijzigtPrijs := true }).voldoet u g = false ∧ (Pachtgrond.aanbod { redelijk := false }).voldoet u g = false ∧
    (Pachtgrond.aanbod { maanden := some 71, omstandigheden := { andere := true } }).voldoet u g = true ∧ (Pachtgrond.aanbod { maanden := some 71, omstandigheden := { beperkingDerden := true } }).voldoet u g = false ∧ (Pachtgrond.aanbod { maanden := some 72 }).voldoet u g = true ∧ ({ maanden := some 72, goed := {} } : Pachtaanbod).korter = false ∧
    (Pachtgrond.aanbod { maanden := some 72, goed := { land := true, landbouw := true, gebouwen := true } }).voldoet u g = false ∧
    (Pachtgrond.aanbod { maanden := some 71, omstandigheden := { andere := true }, schaadtLandbouw := true }).voldoet u g = false ∧ (Pachtgrond.aanbod { maanden := some 71, omstandigheden := { andere := true }, redenVermeld := false }).voldoet u g = false ∧
    (Pachtgrond.aanbod { aanvaard := some (Datum.nr ⟨2026, 4, 2⟩) }).voldoet u g = false ∧ (Pachtgrond.aanbod { aanvaard := some (Datum.nr ⟨2026, 4, 3⟩) }).voldoet u g = true ∧
    (Pachtgrond.aanbod { aanvaard := some (Datum.nr ⟨2026, 3, 20⟩) }).voldoet u (Datum.nr ⟨2026, 3, 19⟩) = true := by decide +kernel

/-- Art. 7:371 lid 2, laatste zin: aanvaardt de pachter een aanbod voor een kortere duur, dan gelden 7:325 lid 6 en 7: niet van rechtswege verlengd, wel eventueel door de rechter. Het aanbod moet op tijd zijn aanvaard. -/
@[artikel "7:371" 2]
def Pachtaanbod.vanRechtswege (a : Pachtaanbod) (uitspraak gegund : Dag) : Bool :=
  a.alsnogAanvaard uitspraak gegund && art7_325_lid5_vanRechtswege .gewoon ((art7_325_lid1_minimumMaanden .gewoon a.goed).getD 0) (a.maanden.getD ((art7_325_lid1_minimumMaanden .gewoon a.goed).getD 0)) a.korter false

@[artikel "7:371" 2, inherit_doc Pachtaanbod.vanRechtswege]
def Pachtaanbod.verlengdDoorRechter (a : Pachtaanbod) (uitspraak gegund : Dag) (vorderingVanPachter nietVoorgedaan nietMeerMogelijk binnenTermijn : Bool) (einde : Dag) (periode : Nat) : Option Dag :=
  art7_325_lid6_verlengdDoorRechter .gewoon (a.maanden.getD 0) (a.korter && a.alsnogAanvaard uitspraak gegund) vorderingVanPachter nietVoorgedaan nietMeerMogelijk binnenTermijn einde periode

/-- **Een aanvaard aanbod voor drie jaar kan de rechter verlengen, een voor een jaar niet.** -/
theorem art7_371_lid2_verlengen : let u := Datum.nr ⟨2026, 3, 2⟩; let g := Datum.nr ⟨2026, 4, 2⟩; let e := Datum.nr ⟨2029, 4, 1⟩
    let a : Pachtaanbod := { maanden := some 36, omstandigheden := { andere := true }, aanvaard := some g }
    a.verlengdDoorRechter u g true true true true e 12 = some (Datum.nr ⟨2030, 4, 1⟩) ∧ { a with maanden := some 12 }.verlengdDoorRechter u g true true true true e 12 = none ∧ { a with aanvaard := none }.verlengdDoorRechter u g true true true true e 12 = none ∧
    { a with aanvaard := some (g + 1) }.verlengdDoorRechter u g true true true true e 12 = none ∧ { a with maanden := some 72 }.verlengdDoorRechter u g true true true true e 12 = none ∧ a.vanRechtswege u g = false ∧ { a with maanden := some 72 }.vanRechtswege u g = true := by decide +kernel

/-! ## Opzeggen en verzet (art. 7:367 tot en met 7:369) -/

/-- Een opzegging (art. 7:367 en 7:368). -/
@[artikel "7:367" 1, artikel "7:367" 2, artikel "7:368"]
structure Pachtopzegging where
  doorVerpachter : Bool
  op : Dag
  tegen : Dag
  vorm : Pachtbericht := .aangetekendeBrief
  gronden : List Pachtgrond := []
  deriving DecidableEq, Repr

/-- Art. 7:367 lid 1 en 2: is de opzegging volgens de regels? Tegen het einde van een termijn van art. 7:325 (`termijneinden`: de eerste dag erna, lezing 2), met ten minste een jaar, bij exploot of aangetekende brief. `opzegbaar`: niet als art. 7:322 lid 1
opzegging uitsluit. Geldt 7:367 niet (7:395 tot en met 7:397), dan blijft alleen art. 7:322 over: dat sluit 7:397 niet uit. -/
@[artikel "7:367" 1, artikel "7:367" 2]
def Pachtopzegging.volgensRegels (z : Pachtopzegging) (r : Pachtregime) (termijneinden : List Dag) (gevolg322 : Option Gevolg322 := none) : Bool :=
  gevolg322.all (·.opzegbaar) && (!r.geldt { artikel := 367 } || (termijneinden.contains z.tegen && decide (termijnEinde z.op 1 < z.tegen) && z.vorm.formeel))

/-- Art. 7:368: een opzegging door de verpachter zonder gronden is nietig. De pachter hoeft geen gronden te noemen. -/
@[artikel "7:368"]
def Pachtopzegging.geldigheid (z : Pachtopzegging) (r : Pachtregime) : Geldigheid :=
  if r.geldt { artikel := 368 } && z.doorVerpachter && z.gronden.isEmpty then ({} : Wetsstrijd).gevolg .meerzijdig else .geldig

/-- Art. 7:367 lid 3: eindigen partijen samen, dan is geen opzegging nodig, maar alleen als zij dat afspraken nadat de pachtovereenkomst tot stand kwam. -/
@[artikel "7:367" 3]
def art7_367_lid3_zonderOpzegging (wederzijds naTotstandkoming : Bool) : Bool := wederzijds && naTotstandkoming

/-- **Een jaar van tevoren, aangetekend, tegen het einde van een termijn, en de verpachter met zijn redenen.** Bij een te laat ingezonden pacht kan niemand opzeggen. -/
theorem art7_367_368_opzeggen : let g := Pachtregime.gewoon; let eind := [Datum.nr ⟨2032, 4, 1⟩]
    let z : Pachtopzegging := { doorVerpachter := true, op := Datum.nr ⟨2031, 3, 31⟩, tegen := Datum.nr ⟨2032, 4, 1⟩, gronden := [.belangen true] }
    z.volgensRegels g eind = true ∧ { z with op := Datum.nr ⟨2031, 4, 1⟩ }.volgensRegels g eind = false ∧ { z with tegen := Datum.nr ⟨2032, 4, 2⟩ }.volgensRegels g eind = false ∧ { z with vorm := .anders }.volgensRegels g eind = false ∧
    { z with vorm := .exploot }.volgensRegels g eind = true ∧ z.volgensRegels g eind (some ⟨false, true, false⟩) = false ∧ { z with vorm := .anders }.volgensRegels { hoogstensZes := true } eind = true ∧ z.volgensRegels { hoogstensZes := true } eind (some ⟨false, true, false⟩) = false ∧
    z.geldigheid g = .geldig ∧ { z with gronden := [] }.geldigheid g = .nietig ∧ { z with gronden := [], doorVerpachter := false }.geldigheid g = .geldig ∧ { z with gronden := [] }.geldigheid { klein := true } = .geldig ∧
    art7_367_lid3_zonderOpzegging true true = true ∧ art7_367_lid3_zonderOpzegging true false = false ∧ art7_367_lid3_zonderOpzegging false true = false := by decide +kernel

/-- Art. 7:367 en 7:368: heeft de opzegging gevolg? Zij is volgens de regels en niet nietig. -/
@[artikel "7:367" 1, artikel "7:367" 2, artikel "7:368"]
def Pachtopzegging.werkt (z : Pachtopzegging) (r : Pachtregime) (termijneinden : List Dag) (gevolg322 : Option Gevolg322 := none) : Bool :=
  z.volgensRegels r termijneinden gevolg322 && z.geldigheid r != .nietig

/-- Het verzet van de pachter (art. 7:369 lid 1). -/
@[artikel "7:369" 1]
structure Pachtverzet where
  op : Dag
  vorm : Pachtbericht := .aangetekendeBrief
  metRedenen : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:369 lid 1: heeft de pachter zich goed en op tijd verzet? Binnen zes weken na de opzegging; eindigt die termijn in een weekend of op een feestdag, dan de werkdag erna. -/
@[artikel "7:369" 1]
def Pachtopzegging.goedVerzet (z : Pachtopzegging) (r : Pachtregime) (v : Pachtverzet) : Bool :=
  r.geldt { artikel := 369 } && z.doorVerpachter && decide (z.op ≤ v.op) && ((AlgemeneTermijnenwet.einddag z.op (.weken 6)).any (decide <| v.op ≤ ·)) && v.vorm.formeel && v.metRedenen

/-- Wat de rechter op de vordering van de verpachter besliste (art. 7:369). -/
@[artikel "7:369" 1, artikel "7:369" 2]
structure Pachtvonnis where
  /-- Het tijdstip waarop de overeenkomst eindigt; `none`: afgewezen. -/
  einde : Option Dag
  /-- De dag waarop de beslissing onherroepelijk werd. -/
  onherroepelijk : Option Dag := none
  /-- Het verweer kwam de rechter kennelijk ongegrond voor, en hij verklaarde het toewijzende vonnis uitvoerbaar bij voorraad. -/
  kennelijkOngegrond : Bool := false
  bijVoorraad : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:369 lid 1: loopt de opgezegde pacht op dag `d` nog (lezing 3)? Een opzegging die niet werkt, verandert niets. Zonder goed verzet eindigt de pacht op de dag waartegen is opgezegd. -/
@[artikel "7:369" 1]
def Pachtopzegging.looptNog (z : Pachtopzegging) (r : Pachtregime) (termijneinden : List Dag) (verzet : Option Pachtverzet) (vonnis : Option Pachtvonnis) (d : Dag) (gevolg322 : Option Gevolg322 := none) : Bool :=
  !z.werkt r termijneinden gevolg322 || decide (d < z.tegen) || (verzet.any (z.goedVerzet r) && match vonnis with
    | none => true
    | some w => match w.einde with
      | none => true
      | some e => decide (d < e) || (!(w.bijVoorraad && w.kennelijkOngegrond) && w.onherroepelijk.all (decide <| d < ·)))

/-- Art. 7:369 lid 2 en 7:370: kan de rechter de vordering toewijzen? Na een goed verzet, en alleen op gronden die in de opzegging staan. `reservaatBillijk`: bij toepassing van art. 7:389 houdt hij bij elke grond rekening met de billijkheid in verband met de bijzondere
aard van de overeenkomst (art. 7:391 lid 2, tweede zin). Vul dit bij elke reservaatpacht in. `none`:
niets ingevuld; dan wijst de regel af als een van de gronden zegt dat 7:389 is toegepast, en neemt hij anders aan dat het geen reservaatpacht is. -/
@[artikel "7:369" 2, artikel "7:370" 1, artikel "7:391" 2]
def Pachtopzegging.toewijsbaar (z : Pachtopzegging) (r : Pachtregime) (termijneinden : List Dag) (verzet : Pachtverzet) (uitspraak gegund : Dag) (reservaatBillijk : Option Bool := none) (gevolg322 : Option Gevolg322 := none) : Bool :=
  r.geldt { artikel := 370 } && z.werkt r termijneinden gevolg322 && z.goedVerzet r verzet && z.gronden.any (·.voldoet uitspraak gegund) && reservaatBillijk.getD (!z.gronden.any fun g => match g with
    | .natuurbeheer reservaat _ => reservaat
    | _ => false)

/-- **Een pachter die zich binnen zes weken verzet, mag blijven tot de rechter onherroepelijk heeft beslist.** Doet hij niets, dan is hij weg op de dag waartegen is opgezegd. Alleen bij een kennelijk ongegrond verweer kan het eerder. Noemde de
verpachter geen gronden, dan loopt de pacht ook zonder verzet door. Onder 7:397 bestaat dit verzet niet. -/
theorem art7_369_verzet : let g := Pachtregime.gewoon
    let z : Pachtopzegging := { doorVerpachter := true, op := Datum.nr ⟨2026, 3, 2⟩, tegen := Datum.nr ⟨2027, 4, 1⟩, gronden := [.belangen true] }
    let v : Pachtverzet := { op := Datum.nr ⟨2026, 4, 13⟩ }
    let na := Datum.nr ⟨2027, 6, 1⟩; let ein := [Datum.nr ⟨2027, 4, 1⟩]
    z.looptNog g ein none none na (some ⟨false, true, false⟩) = true ∧ z.toewijsbaar g ein { op := Datum.nr ⟨2026, 4, 13⟩ } na na none (some ⟨false, true, false⟩) = false ∧
    { z with gronden := [] }.looptNog g ein none none na = true ∧ { z with vorm := .anders }.looptNog g ein none none na = true ∧ z.looptNog { hoogstensZes := true } ein (some { op := Datum.nr ⟨2026, 4, 13⟩ }) none na = false ∧
    { z with op := Datum.nr ⟨2026, 4, 1⟩ }.toewijsbaar g ein { op := Datum.nr ⟨2026, 4, 13⟩ } na na = false ∧ (
    let w : Pachtvonnis := { einde := some (Datum.nr ⟨2027, 5, 1⟩), onherroepelijk := some (Datum.nr ⟨2027, 9, 1⟩) }
    z.goedVerzet g v = true ∧ z.goedVerzet g { op := z.op } = true ∧ z.goedVerzet g { op := z.op - 1 } = false ∧ z.looptNog g ein none none z.tegen = false ∧
    z.looptNog g ein (some v) (some { w with bijVoorraad := true, kennelijkOngegrond := true }) (Datum.nr ⟨2027, 5, 1⟩) = false ∧ z.looptNog g ein (some v) (some { w with bijVoorraad := true, kennelijkOngegrond := true }) (Datum.nr ⟨2027, 4, 30⟩) = true ∧
    { z with gronden := [.belangen false, .belangen true] }.toewijsbaar g ein v na na = true ∧ { z with gronden := [.belangen true, .natuurbeheer true true] }.toewijsbaar g ein v na na = false ∧ z.goedVerzet g { v with op := Datum.nr ⟨2026, 4, 14⟩ } = false ∧ z.goedVerzet g { v with vorm := .anders } = false ∧ z.goedVerzet g { v with metRedenen := false } = false ∧
    { z with op := Datum.nr ⟨2026, 3, 1⟩ }.goedVerzet g { op := Datum.nr ⟨2026, 4, 13⟩ } = true ∧ { z with doorVerpachter := false }.goedVerzet g v = false ∧
    z.looptNog g ein none none na = false ∧ z.looptNog g ein none none (Datum.nr ⟨2027, 3, 31⟩) = true ∧ z.looptNog g ein (some v) none na = true ∧ z.looptNog g ein (some v) (some w) na = true ∧ z.looptNog g ein (some v) (some w) (Datum.nr ⟨2027, 9, 1⟩) = false ∧
    z.looptNog g ein (some v) (some { w with bijVoorraad := true, kennelijkOngegrond := true }) na = false ∧ z.looptNog g ein (some v) (some { w with bijVoorraad := true }) na = true ∧ z.looptNog g ein (some v) (some { w with einde := none }) (Datum.nr ⟨2030, 1, 1⟩) = true ∧
    z.looptNog g ein (some v) (some { w with onherroepelijk := none }) (Datum.nr ⟨2030, 1, 1⟩) = true ∧
    z.toewijsbaar g ein v na na = true ∧ z.toewijsbaar g ein v na na (some true) = true ∧ z.toewijsbaar g ein v na na (some false) = false ∧ { z with gronden := [.natuurbeheer true true] }.toewijsbaar g ein v na na = false ∧ { z with gronden := [.natuurbeheer true true] }.toewijsbaar g ein v na na (some true) = true ∧ { z with gronden := [.belangen false] }.toewijsbaar g ein v na na = false ∧ z.toewijsbaar g ein { v with vorm := .anders } na na = false ∧ z.toewijsbaar { teelt := true } ein v na na = false) := by decide +kernel

/-! ## Na de toewijzing (art. 7:372 tot en met 7:374) -/

/-- Art. 7:372 lid 1: vanaf welke dag de pachter kan worden ontruimd: het tijdstip dat de rechter bij de toewijzing vaststelt. De toewijzing geldt als veroordeling tot ontruiming tegen dat tijdstip. -/
@[artikel "7:372" 1]
def art7_372_lid1_ontruimingstitel (r : Pachtregime) (toegewezen : Bool) (tijdstip : Dag) : Option Dag := if r.geldt { artikel := 372 } && toegewezen then some tijdstip else none

/-- Art. 7:372 lid 2: het bedrag voor verhuis- en inrichtingskosten dat de verpachter betaalt. De rechter kan het vaststellen als in het verpachte bedrijfsgebouwen zijn begrepen. Trekt de verpachter de vordering op tijd in, dan betaalt hij alleen de
proceskosten (art. 7:297 lid 2 en 3). -/
@[artikel "7:372" 2]
def art7_372_lid2_tegemoetkoming (r : Pachtregime) (toegewezen bedrijfsgebouwen : Bool) (vastgesteld : Nat) (intrekkenTot : Dag) (ingetrokken : Option Dag) : Nat :=
  if r.geldt { artikel := 372 } && toegewezen && bedrijfsgebouwen && !alleenProceskosten intrekkenTot ingetrokken then vastgesteld else 0

/-- **Alleen wie ook gebouwen pacht, kan verhuiskosten krijgen**, en niet als de verpachter zich op tijd bedenkt. -/
theorem art7_372_toewijzing (t : Dag) : let g := Pachtregime.gewoon
    art7_372_lid1_ontruimingstitel g true t = some t ∧ art7_372_lid1_ontruimingstitel g false t = none ∧ art7_372_lid1_ontruimingstitel { klein := true } true t = none ∧ art7_372_lid2_tegemoetkoming g true true 500 t none = 500 ∧
    art7_372_lid2_tegemoetkoming g true false 500 t none = 0 ∧ art7_372_lid2_tegemoetkoming g false true 500 t none = 0 ∧ art7_372_lid2_tegemoetkoming g true true 500 t (some t) = 0 ∧ art7_372_lid2_tegemoetkoming g true true 500 t (some (t + 1)) = 500 ∧
    art7_372_lid2_tegemoetkoming { teelt := true } true true 500 t none = 0 := by
  have hg : Pachtregime.gewoon.geldt { artikel := 372 } = true := by decide
  have hk : ({ klein := true } : Pachtregime).geldt { artikel := 372 } = false := by decide
  have ht : ({ teelt := true } : Pachtregime).geldt { artikel := 372 } = false := by decide
  simp [art7_372_lid1_ontruimingstitel, art7_372_lid2_tegemoetkoming, alleenProceskosten, hg, hk, ht, Nat.not_succ_le_self]

/-- Hoe het tot het einde kwam (art. 7:373 lid 1 en 7:377 lid 9). -/
@[artikel "7:373" 1, artikel "7:377" 9]
inductive Pachteindeweg where
  /-- Na een opzegging stemde de pachter toe. -/
  | toegestemd
  /-- Na een opzegging wees de rechter de vordering toe. -/
  | toegewezen
  /-- De rechter ontbond volgens art. 7:377. -/
  | ontbonden377
  /-- Anders, bijvoorbeeld doordat de termijn afliep. -/
  | anders
  deriving DecidableEq, Repr

/-- De verpachter kreeg de pachter eruit voor eigen gebruik of een ander doel (art. 7:373). -/
@[artikel "7:373" 1, artikel "7:373" 2, artikel "7:377" 9]
structure Pachtvoornemen where
  /-- De grond van de opzegging, of van de ontbinding (art. 7:377 lid 9). -/
  grond : Pachtgrond
  weg : Pachteindeweg := .toegewezen
  /-- De laatste dag van de pacht. -/
  einde : Dag
  /-- De dag waarop het duurzaam in gebruik werd genomen of de bestemming kreeg. -/
  uitgevoerd : Option Dag := none
  /-- Door wie het in gebruik is genomen; `none`: de verpachter zelf. -/
  door : Option Pachtrelatie := none
  /-- Wat over de wil is bewezen: `some true` als hij er wel was, `some false` als hij er niet was. -/
  bewezen : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 7:373 lid 2: is het plan binnen een jaar na het einde uitgevoerd? Eigen gebruik mag ook door zijn partner, familie in de eerste graad of pleegkind. -/
@[artikel "7:373" 2]
def Pachtvoornemen.binnenJaar (p : Pachtvoornemen) : Bool :=
  p.uitgevoerd.any (decide <| · ≤ termijnEinde p.einde 1) && match p.grond with
    | .eigenGebruik _ => p.door.all (·.eersteGraad)
    | _ => true

/-- Art. 7:373 lid 1 en 2: moet de verpachter schade vergoeden? Alleen bij grond b of e, en als de wil in werkelijkheid ontbrak. Dat wordt aangenomen als er binnen een jaar niets van kwam, "behoudens tegenbewijs". -/
@[artikel "7:373" 1, artikel "7:373" 2, artikel "7:377" 9]
def Pachtvoornemen.schadeplichtig (p : Pachtvoornemen) (r : Pachtregime) : Bool :=
  (match p.weg, p.grond with
    | .toegestemd, .eigenGebruik _ | .toegestemd, .bestemming .. | .toegewezen, .eigenGebruik _ | .toegewezen, .bestemming .. => r.geldt { artikel := 373 }
    | .ontbonden377, .bestemming .. => r.geldt { artikel := 377 }
    | _, _ => false) && !p.bewezen.getD p.binnenJaar

/-- Art. 7:373 lid 1, 3 en 4: wat de pachter op dag `d` kan vorderen: zijn schade, en ten minste het bedrag dat de rechter in zijn beslissing (art. 7:372, of de ontbinding) al bepaalde. Na vijf jaar na het einde vervalt de vordering. -/
@[artikel "7:373" 1, artikel "7:373" 3, artikel "7:373" 4]
def Pachtvoornemen.vordering (p : Pachtvoornemen) (r : Pachtregime) (vooraf : Option Nat) (schade : Nat) (d : Dag) : Nat :=
  if p.schadeplichtig r && decide (d ≤ termijnEinde p.einde 5) then max schade (if p.weg == .toegestemd then 0 else vooraf.getD 0) else 0

/-- **Wie opzegt voor eigen gebruik en er een jaar niets mee doet, betaalt, tenzij hij bewijst dat hij het echt van plan was.** Gaat zijn dochter er boeren, dan is dat goed; zijn neef niet. De pachter heeft vijf jaar. -/
theorem art7_373_smoes : let g := Pachtregime.gewoon
    let p : Pachtvoornemen := { grond := .eigenGebruik {}, einde := Datum.nr ⟨2026, 4, 1⟩ }
    let gebruikt (d : Datum) (door : Option Pachtrelatie) : Pachtvoornemen := { p with uitgevoerd := some d.nr, door := door }
    p.schadeplichtig g = true ∧ { p with bewezen := some true }.schadeplichtig g = false ∧ (gebruikt ⟨2027, 4, 1⟩ none).schadeplichtig g = false ∧ (gebruikt ⟨2027, 4, 2⟩ none).schadeplichtig g = true ∧
    { gebruikt ⟨2026, 5, 1⟩ none with bewezen := some false }.schadeplichtig g = true ∧ (gebruikt ⟨2026, 5, 1⟩ (some pachtkind)).schadeplichtig g = false ∧ (gebruikt ⟨2026, 5, 1⟩ (some (.bloedverwant ⟨2, 1⟩))).schadeplichtig g = true ∧
    { p with grond := .belangen true }.schadeplichtig g = false ∧ { p with grond := .bestemming {} true }.schadeplichtig g = true ∧ { p with grond := .bestemming {} true, uitgevoerd := some (Datum.nr ⟨2026, 9, 1⟩) }.schadeplichtig g = false ∧ { p with weg := .anders }.schadeplichtig g = false ∧ { p with weg := .toegestemd }.schadeplichtig g = true ∧ { p with weg := .toegestemd }.vordering g (some 900) 500 (Datum.nr ⟨2031, 4, 1⟩) = 500 ∧
    { p with grond := .bestemming {} true, weg := .ontbonden377 }.schadeplichtig { hoogstensZes := true } = true ∧ { p with grond := .bestemming {} true }.schadeplichtig { hoogstensZes := true } = false ∧
    { p with grond := .bestemming {} true, weg := .ontbonden377 }.schadeplichtig { klein := true } = false ∧ p.schadeplichtig { klein := true } = false ∧
    p.vordering g (some 900) 500 (Datum.nr ⟨2031, 4, 1⟩) = 900 ∧ p.vordering g (some 900) 1500 (Datum.nr ⟨2031, 4, 1⟩) = 1500 ∧ p.vordering g none 500 (Datum.nr ⟨2031, 4, 2⟩) = 0 := by decide +kernel

/-- Een beëindiging die maar een deel van het verpachte raakt (art. 7:374, 7:377 lid 2 en 7:387 lid 3). -/
@[artikel "7:374", artikel "7:377" 2, artikel "7:387" 3]
structure Deelbeeindiging where
  /-- De dag waarop de maand voor de pachter begint: het vonnis is onaantastbaar of in kracht van gewijsde, of (art. 7:387) de beëindiging zelf. -/
  vanaf : Dag
  /-- De dag waarop de pacht van het eerste deel eindigt. -/
  eindeDeel : Dag
  /-- Het bericht waarmee de pachter ook de rest beëindigt. -/
  bericht : Option (Dag × Pachtbericht) := none
  deriving DecidableEq, Repr

/-- Art. 7:374, 7:377 lid 2 en 7:387 lid 3: de dag waarop de pachter ook de rest beëindigt; `none`: hij houdt de rest. Het bericht moet bij aangetekende brief en binnen een maand. -/
@[artikel "7:374", artikel "7:377" 2, artikel "7:387" 3]
def Deelbeeindiging.restEindigt (b : Deelbeeindiging) : Option Dag :=
  if b.bericht.any fun (d, v) => binnenPachtmaanden b.vanaf 1 d && v == .aangetekendeBrief then some b.eindeDeel else none

/-- Art. 7:374, tweede zin, en 7:377 lid 2, eerste zin: de tegenprestatie voor de rest, "dienovereenkomstig" lager: naar verhouding van de waarde van het gebruik van de rest (`rest`) tot die van het geheel. -/
@[artikel "7:374", artikel "7:377" 2]
def restprijs (prijs rest geheel : Nat) : Nat := prijs * rest / geheel

/-- Art. 7:374, eerste zin: kan de rechter de vordering voor een deel toewijzen? Op verzoek van een partij of ambtshalve, op grond van de billijkheid. -/
@[artikel "7:374"]
def art7_374_gedeeltelijk (r : Pachtregime) (toewijsbaar billijk : Bool) : Bool := r.geldt { artikel := 374 } && toewijsbaar && billijk

/-- **Raakt de pachter een deel kwijt, dan betaalt hij minder en mag hij binnen een maand ook van de rest af.** Dat kan alleen met een aangetekende brief. -/
theorem art7_374_rest : let b : Deelbeeindiging := { vanaf := Datum.nr ⟨2026, 3, 2⟩, eindeDeel := Datum.nr ⟨2026, 11, 1⟩ }
    { b with bericht := some (Datum.nr ⟨2026, 4, 2⟩, .aangetekendeBrief) }.restEindigt = some (Datum.nr ⟨2026, 11, 1⟩) ∧ { b with bericht := some (Datum.nr ⟨2026, 4, 3⟩, .aangetekendeBrief) }.restEindigt = none ∧
    { b with bericht := some (Datum.nr ⟨2026, 4, 2⟩, .exploot) }.restEindigt = none ∧ b.restEindigt = none ∧ restprijs 9000 2 3 = 6000 ∧
    art7_374_gedeeltelijk .gewoon true true = true ∧ art7_374_gedeeltelijk .gewoon true false = false ∧ art7_374_gedeeltelijk .gewoon false true = false ∧ art7_374_gedeeltelijk { klein := true } true true = false := by decide +kernel

/-! ## Ontbinding wegens een tekortkoming (art. 7:376) -/

/-- Waarin de pachter tekortschoot (art. 7:376 lid 1 en 4). -/
@[artikel "7:376" 1, artikel "7:376" 4]
inductive Pachttekort where
  /-- Lid 1 onder a: hij gebruikt het gepachte niet langer voor de landbouw. -/
  | geenLandbouw
  /-- Lid 1 onder b: hij leeft beheersverplichtingen voor natuurwaarden, die in de overeenkomst zijn vastgelegd, niet na. -/
  | beheerNietNageleefd (vastgelegd : Bool)
  /-- Lid 1 onder b: hij bracht aan die natuurwaarden anderszins schade toe. -/
  | natuurschade
  /-- Lid 4: hij volgde aanwijzingen van de rechter niet binnen de termijn op. `nietToerekenbaar`: hij maakt aannemelijk dat hem dat niet kan worden toegerekend. -/
  | aanwijzingNietOpgevolgd (nietToerekenbaar : Bool)
  /-- Iets anders, beoordeeld volgens art. 7:346, 7:347 en de overeenkomst. -/
  | gedrag (p : Pachtersgedrag)
  deriving DecidableEq, Repr

/-- Art. 7:376 lid 1 en 4: geldt dit op dag `d` als tekortkoming van de pachter? Is 7:376 uitgesloten, dan telt alleen het gewone gedrag. -/
@[artikel "7:376" 1, artikel "7:376" 4]
def Pachttekort.telt (r : Pachtregime) (d : Dag) : Pachttekort → Bool
  | .geenLandbouw | .natuurschade => r.geldt { artikel := 376 }
  | .beheerNietNageleefd vastgelegd => r.geldt { artikel := 376 } && vastgelegd
  | .aanwijzingNietOpgevolgd nietToerekenbaar => r.geldt { artikel := 376 } && !nietToerekenbaar
  | .gedrag p => p.tekort d

/-- Art. 7:376 lid 1: kan de pacht zo worden ontbonden? Wegens een tekortkoming van de pachter alleen door de rechter. Bij een gebrek als bedoeld in art. 7:343 lid 1 (`bevoegd343`, zie `art7_343_lid1_bevoegd`) kan het ook met een verklaring. -/
@[artikel "7:376" 1]
def art7_376_lid1_ontbonden (r : Pachtregime) (bevoegd343 : Bool) (o : Ontbindingswijze) : Option Dag :=
  if !r.geldt { artikel := 376 } || bevoegd343 then o.op else match o with
    | .uitspraak d => some d
    | _ => none

/-- Art. 7:376 lid 2: tot en met welke dag de pachter alsnog kan nakomen. De rechter kan hem op zijn verlangen "nog een betrekkelijk korte termijn" gunnen; is hij dan nagekomen, dan volgt geen ontbinding. -/
@[artikel "7:376" 2]
def art7_376_lid2_alsnog (r : Pachtregime) (verlangd : Bool) (gegund nagekomen : Option Dag) : Bool :=
  r.geldt { artikel := 376 } && verlangd && gegund.any fun g => nagekomen.any (decide <| · ≤ g)

/-- Art. 7:376 lid 3: kan de rechter aanwijzingen geven over het onderhoud? Na een onderzoek dat hij op verzoek van de verpachter beval, als dat er aanleiding toe geeft, en met een termijn. -/
@[artikel "7:376" 3]
def art7_376_lid3_aanwijzingen (r : Pachtregime) (verzoekVerpachter onderzocht aanleiding termijnBepaald : Bool) : Bool :=
  r.geldt { artikel := 376 } && verzoekVerpachter && onderzocht && aanleiding && termijnBepaald

/-- **Een verpachter kan de pacht niet zelf met een brief ontbinden, ook niet als de pachter stopt met boeren.** Daarvoor is de rechter nodig. Bij een klein perceel kan de brief wel. Wie de aanwijzingen van de rechter negeert, schiet tekort, tenzij hij daar niets aan
kan doen. -/
theorem art7_376_rechter (d : Dag) : let g := Pachtregime.gewoon; let brief : Ontbindingswijze := .verklaring .schriftelijk ⟨some d, d, false, none⟩
    art7_376_lid1_ontbonden g false brief = none ∧ art7_376_lid1_ontbonden g false (.uitspraak d) = some d ∧ art7_376_lid1_ontbonden g (art7_343_lid1_bevoegd { genotNietVerwacht := true } true false true) brief = some d ∧ art7_376_lid1_ontbonden { klein := true } false brief = some d ∧
    art7_376_lid1_ontbonden { teelt := true, hoogstensZes := true } false brief = none ∧
    Pachttekort.geenLandbouw.telt { klein := true } d = false ∧ Pachttekort.geenLandbouw.telt g d = true ∧ Pachttekort.natuurschade.telt g d = true ∧ (Pachttekort.beheerNietNageleefd true).telt g d = true ∧ (Pachttekort.beheerNietNageleefd false).telt g d = false ∧
    (Pachttekort.aanwijzingNietOpgevolgd false).telt g d = true ∧ (Pachttekort.aanwijzingNietOpgevolgd true).telt g d = false ∧ (Pachttekort.gedrag { goedPachter := false }).telt g d = true ∧ (Pachttekort.gedrag {}).telt g d = false := by
  refine ⟨rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [Pachttekort.telt, Pachtersgedrag.tekort], rfl⟩ <;>
    simp [art7_376_lid1_ontbonden, Ontbindingswijze.op, Verklaringsvorm.voldoet, Bezorging.werktOp, show art7_343_lid1_bevoegd { genotNietVerwacht := true } true false true = true by decide, show ({ klein := true } : Pachtregime).geldt { artikel := 376 } = false by decide]

/-- **De rechter kan de pachter nog een kans geven, en eerst laten onderzoeken of hij het land goed onderhoudt.** -/
theorem art7_376_kans : let g := Pachtregime.gewoon
    art7_376_lid2_alsnog g true (some 100) (some 100) = true ∧ art7_376_lid2_alsnog g true (some 100) (some 101) = false ∧ art7_376_lid2_alsnog g false (some 100) (some 100) = false ∧ art7_376_lid2_alsnog g true none (some 100) = false ∧
    art7_376_lid2_alsnog g true (some 100) none = false ∧ art7_376_lid2_alsnog { klein := true } true (some 100) (some 100) = false ∧
    art7_376_lid3_aanwijzingen g true true true true = true ∧ art7_376_lid3_aanwijzingen g false true true true = false ∧ art7_376_lid3_aanwijzingen g true false true true = false ∧ art7_376_lid3_aanwijzingen g true true false true = false ∧
    art7_376_lid3_aanwijzingen g true true true false = false ∧ art7_376_lid3_aanwijzingen { klein := true } true true true true = false := by decide

/-! ## Ontbinding voor een ander doel (art. 7:377) -/

/-- Art. 7:377 lid 1: ontbindt de rechter op vordering van de verpachter, geheel of voor een deel? -/
@[artikel "7:377" 1]
def art7_377_lid1_ontbindt (r : Pachtregime) (vorderingVerpachter : Bool) (n : Nietlandbouwdoel) : Bool := r.geldt { artikel := 377 } && vorderingVerpachter && n.voldoet

/-- Een pacht die voor een ander doel wordt ontbonden, met wat de schadeloosstelling bepaalt (art. 7:377 lid 3 tot en met 7). -/
@[artikel "7:377" 3, artikel "7:377" 4, artikel "7:377" 5, artikel "7:377" 6, artikel "7:377" 7]
structure Bestemmingsontbinding where
  regime : Pachtregime := .gewoon
  goed : Pachtgoed
  ingang : Dag
  /-- De afgesproken duur in maanden; `none`: voor onbepaalde tijd. -/
  duur : Option Nat
  /-- Lid 7: de pacht geldt volgens art. 7:322 voor onbepaalde tijd, omdat niet op tijd is ingezonden. -/
  volgens322 : Bool := false
  /-- Lid 4: aangegaan voor een kortere duur, maar daarna voor zes jaar verlengd. -/
  kortDaarnaVerlengd : Bool := false
  /-- De eerste dag na de termijn die nu loopt, als de pacht al is verlengd; `none`: de eerste termijn loopt nog. -/
  lopendTot : Option Dag := none
  ontbonden : Dag
  /-- Lid 5: de pachtverhouding begon nadat het omgevingsplan aan het verpachte een niet-landbouwfunctie gaf. -/
  naFunctiewijziging : Bool := false
  /-- Lid 6: wie het verpachte achtereenvolgens persoonlijk voor de landbouw gebruikte sinds een tijdstip vóór het besluit tot vaststelling van dat plan: de relatie van elke opvolger tot de vorige gebruiker. `none`: niet al die tijd zo gebruikt. -/
  opvolgers : Option (List Pachtrelatie) := none
  deriving DecidableEq, Repr

/-- Art. 7:377 lid 6: is het land al van vóór het plan bij opeenvolgende gebruikers in een betrekking van art. 7:363 lid 1? -/
@[artikel "7:377" 6]
def Bestemmingsontbinding.familieVanVoorPlan (b : Bestemmingsontbinding) : Bool := b.opvolgers.any fun o => o.all fun p => p.naaste || p == .medepachter

/-- Art. 7:377 lid 5 en 6: geldt de beperking voor pacht van na de functiewijziging? Niet bij zo'n reeks gebruikers. -/
@[artikel "7:377" 5, artikel "7:377" 6]
def Bestemmingsontbinding.beperkt (b : Bestemmingsontbinding) : Bool := b.naFunctiewijziging && !b.familieVanVoorPlan

/-- Art. 7:377 lid 5: "twaalf, onderscheidenlijk zes jaren" voor een hoeve en voor los land, in maanden. Die getallen staan in lid 5 zelf en gelden dus ook als 7:325 is uitgesloten. -/
@[artikel "7:377" 5]
def Bestemmingsontbinding.grensLid5 (b : Bestemmingsontbinding) : Nat := (art7_325_lid1_minimumMaanden .gewoon b.goed).getD 0

/-- Geldt de overeenkomst voor ten minste de duur van art. 7:325 lid 1? Ook als niets is afgesproken; dan geldt die duur. -/
@[artikel "7:377" 4]
def Bestemmingsontbinding.wettelijkeDuur (b : Bestemmingsontbinding) : Bool := (art7_325_lid1_minimumMaanden b.regime b.goed).any fun m => b.duur.all (decide <| m ≤ ·)

/-- De duur waarmee wordt gerekend, in maanden: de afgesproken duur; zonder afspraak die van art. 7:325 lid 1 (lezing 8); en bij de beperking van lid 5 hoogstens twaalf of zes jaar. -/
@[artikel "7:377" 5, artikel "7:377" 7]
def Bestemmingsontbinding.rekenduur (b : Bestemmingsontbinding) : Nat :=
  let duur := b.duur.getD ((art7_325_lid1_minimumMaanden b.regime b.goed).getD 0)
  if b.beperkt then min duur b.grensLid5 else duur

/-- De eerste termijngrens na dag `op`, als er vanaf `einde` telkens zes jaar bij komt. Tien verlengingen zijn genoeg voor zestig jaar. -/
def verlengdTotNa (op : Dag) : Nat → Dag → Dag
  | 0, einde => einde
  | n + 1, einde => if einde ≤ op then verlengdTotNa op n (art7_325_lid5_verlengd einde) else einde

/-- Art. 7:377 lid 3, 5 en 7: tot welke dag (niet meegerekend) de pachter zonder ontbinding had kunnen blijven. Is een langere pacht door lid 5 tot twaalf of zes jaar beperkt, dan wordt zij
geacht telkens voor zes jaar te zijn verlengd. Anders telt de termijn die nu loopt; is die niet gegeven, dan verlengt de regel een pacht van de wettelijke duur zelf (art. 7:325 lid 5), een pacht van art. 7:322 ook (lezing 12), en een
kortere die voor zes jaar is verlengd ook. -/
@[artikel "7:377" 3, artikel "7:377" 5, artikel "7:377" 7]
def Bestemmingsontbinding.hadKunnenBlijvenTot (b : Bestemmingsontbinding) : Dag :=
  let einde := eersteDagNaMaanden b.ingang b.rekenduur
  if b.beperkt && b.duur.any (decide <| b.grensLid5 < ·) then verlengdTotNa b.ontbonden 10 einde
  else b.lopendTot.getD (if b.kortDaarnaVerlengd then verlengdTotNa b.ontbonden 10 (art7_325_lid5_verlengd einde) else if b.wettelijkeDuur || b.volgens322 then verlengdTotNa b.ontbonden 10 einde else einde)

/-- Art. 7:377 lid 3: de dagen waarover de verpachter de pachter schadeloos stelt. -/
@[artikel "7:377" 3]
def Bestemmingsontbinding.dagen (b : Bestemmingsontbinding) : Nat := if b.regime.geldt { artikel := 377 } then b.hadKunnenBlijvenTot - b.ontbonden else 0

/-- Art. 7:377 lid 4 tot en met 7: telt ook mee dat de pacht had kunnen worden verlengd? Bij ten minste de wettelijke duur, na een verlenging voor zes jaar, en bij art. 7:322; niet bij de beperking van lid 5. Dat de verpachter het land een ander doel wil geven,
telt bij die mogelijkheid niet mee (lid 4, tweede zin). -/
@[artikel "7:377" 4, artikel "7:377" 5, artikel "7:377" 6, artikel "7:377" 7]
def Bestemmingsontbinding.verlengingTeltMee (b : Bestemmingsontbinding) : Bool :=
  b.regime.geldt { artikel := 377 } && !b.beperkt && (b.volgens322 || b.kortDaarnaVerlengd || b.wettelijkeDuur)

/-- Art. 7:377 lid 4, tweede zin, en lid 8: een omstandigheid waarop bij de schadeloosstelling niet wordt gelet. -/
@[artikel "7:377" 4, artikel "7:377" 8]
inductive Schadeloosfactor where
  /-- Lid 4, tweede zin: het voornemen van de verpachter om het verpachte niet meer voor de landbouw te bestemmen, bij de vraag of zou zijn verlengd. -/
  | voornemenVerpachter
  /-- Lid 8: een feitelijke verandering. `omTeVerhogen`: kennelijk aangebracht om de schadeloosstelling te verhogen. -/
  | verandering (omTeVerhogen : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:377 lid 4 en 8: telt dit mee? -/
@[artikel "7:377" 4, artikel "7:377" 8]
def Schadeloosfactor.teltMee : Schadeloosfactor → Bool
  | .voornemenVerpachter => false
  | .verandering omTeVerhogen => !omTeVerhogen

/-- **Moet het land wijken voor een woonwijk, dan ontbindt de rechter, en krijgt de pachter de rest van zijn termijn vergoed.** Bij de gewone duur telt mee dat hij nog zou zijn verlengd. Een snel gebouwde schuur verhoogt de vergoeding niet. -/
theorem art7_377_woonwijk : let g := Pachtregime.gewoon; let land : Pachtgoed := { land := true, landbouw := true }
    let b : Bestemmingsontbinding := { goed := land, ingang := Datum.nr ⟨2026, 4, 1⟩, duur := some 72, ontbonden := Datum.nr ⟨2032, 3, 1⟩ }
    art7_377_lid1_ontbindt g true { inOmgevingsplan := true, onherroepelijk := true } = true ∧ art7_377_lid1_ontbindt g false { algemeenBelang := true } = false ∧ art7_377_lid1_ontbindt g true {} = false ∧
    art7_377_lid1_ontbindt { klein := true } true { algemeenBelang := true } = false ∧ art7_377_lid1_ontbindt { teelt := true, hoogstensZes := true } true { algemeenBelang := true } = true ∧
    b.dagen = 31 ∧ b.verlengingTeltMee = true ∧ { b with duur := none }.verlengingTeltMee = true ∧ { b with regime := { langerDanZes := true }, duur := some 96 }.verlengingTeltMee = false ∧ { b with regime := { langerDanZes := true }, duur := some 96 }.hadKunnenBlijvenTot = Datum.nr ⟨2034, 4, 1⟩ ∧
    { b with regime := { klein := true } }.dagen = 0 ∧ { b with ontbonden := Datum.nr ⟨2033, 1, 1⟩ }.hadKunnenBlijvenTot = Datum.nr ⟨2038, 4, 1⟩ ∧ { b with duur := some 60 }.verlengingTeltMee = false ∧ { b with duur := some 60, kortDaarnaVerlengd := true }.verlengingTeltMee = true ∧ { b with duur := some 60, kortDaarnaVerlengd := true }.hadKunnenBlijvenTot = Datum.nr ⟨2037, 4, 1⟩ ∧
    { b with ontbonden := Datum.nr ⟨2033, 4, 1⟩, lopendTot := some (Datum.nr ⟨2038, 4, 1⟩) }.hadKunnenBlijvenTot = Datum.nr ⟨2038, 4, 1⟩ ∧
    Schadeloosfactor.voornemenVerpachter.teltMee = false ∧ (Schadeloosfactor.verandering true).teltMee = false ∧ (Schadeloosfactor.verandering false).teltMee = true := by decide +kernel

/-- **Wie pacht nadat het land al voor woningen was bestemd, krijgt minder.** Een contract van dertig jaar telt dan als zes jaar, met telkens zes jaar erbij, en een kans op verlenging telt niet mee. Zit dezelfde familie er al van vóór het plan, dan geldt die beperking niet. -/
@[verkeerdeVerwijzing in "7:377" lid 6, staat "7:377" lid 2, bedoeld "7:377" lid 4]
theorem art7_377_lid5_lid6 : let land : Pachtgoed := { land := true, landbouw := true }
    let b : Bestemmingsontbinding := { goed := land, ingang := Datum.nr ⟨2026, 4, 1⟩, duur := some 360, ontbonden := Datum.nr ⟨2030, 1, 1⟩, naFunctiewijziging := true }
    b.hadKunnenBlijvenTot = Datum.nr ⟨2032, 4, 1⟩ ∧ b.verlengingTeltMee = false ∧ { b with ontbonden := Datum.nr ⟨2032, 4, 1⟩ }.hadKunnenBlijvenTot = Datum.nr ⟨2038, 4, 1⟩ ∧ { b with ontbonden := Datum.nr ⟨2040, 4, 1⟩ }.hadKunnenBlijvenTot = Datum.nr ⟨2044, 4, 1⟩ ∧
    { b with goed := { land with gebouwen := true } }.hadKunnenBlijvenTot = Datum.nr ⟨2038, 4, 1⟩ ∧ { b with duur := some 36, lopendTot := some (Datum.nr ⟨2031, 4, 1⟩) }.hadKunnenBlijvenTot = Datum.nr ⟨2031, 4, 1⟩ ∧ { b with duur := some 36 }.hadKunnenBlijvenTot = Datum.nr ⟨2029, 4, 1⟩ ∧ { b with regime := { langerDanZes := true } }.hadKunnenBlijvenTot = Datum.nr ⟨2032, 4, 1⟩ ∧
    { b with duur := some 72, ontbonden := Datum.nr ⟨2033, 4, 1⟩, lopendTot := some (Datum.nr ⟨2040, 4, 1⟩) }.hadKunnenBlijvenTot = Datum.nr ⟨2040, 4, 1⟩ ∧
    { b with naFunctiewijziging := false }.hadKunnenBlijvenTot = Datum.nr ⟨2056, 4, 1⟩ ∧
    { b with opvolgers := some [pachtkind, .medepachter] }.hadKunnenBlijvenTot = Datum.nr ⟨2056, 4, 1⟩ ∧ { b with opvolgers := some [pachtkind] }.verlengingTeltMee = true ∧ { b with opvolgers := some [pachtkind, .geen] }.beperkt = true ∧
    { b with opvolgers := some [] }.beperkt = false := by decide +kernel

/-- **Geldt de pacht voor onbepaalde tijd omdat niemand haar inzond, dan telt de afgesproken duur, en zonder afspraak de wettelijke.** Is die duur al voorbij, dan komt er telkens zes jaar bij, want de pacht loopt nog;
ook als het land al een andere functie had (lezing 12). -/
theorem art7_377_lid7_onbepaald : let land : Pachtgoed := { land := true, landbouw := true }
    let b : Bestemmingsontbinding := { goed := land, ingang := Datum.nr ⟨2026, 4, 1⟩, duur := none, volgens322 := true, ontbonden := Datum.nr ⟨2030, 1, 1⟩ }
    b.hadKunnenBlijvenTot = Datum.nr ⟨2032, 4, 1⟩ ∧ { b with duur := some 240 }.hadKunnenBlijvenTot = Datum.nr ⟨2046, 4, 1⟩ ∧ b.verlengingTeltMee = true ∧ { b with duur := some 36 }.verlengingTeltMee = true ∧ { b with duur := some 36 }.hadKunnenBlijvenTot = Datum.nr ⟨2035, 4, 1⟩ ∧ { b with duur := some 36, ontbonden := Datum.nr ⟨2028, 1, 1⟩ }.hadKunnenBlijvenTot = Datum.nr ⟨2029, 4, 1⟩ ∧ { b with naFunctiewijziging := true }.verlengingTeltMee = false ∧
    { b with duur := some 36, naFunctiewijziging := true }.hadKunnenBlijvenTot = Datum.nr ⟨2035, 4, 1⟩ := by decide +kernel

end Wetgeving.BurgerlijkWetboek
