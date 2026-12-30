import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Handelingsbekwaamheid
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vernietiging
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vruchtgebruik
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Algemeen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Versterf

/-!
# Burgerlijk Wetboek Boek 4, titel 4, afdeling 1: uiterste wilsbeschikkingen in het algemeen (art. 4:42–4:54)

Bron: BWBR0002761, toestand 1 juli 2025.
<https://wetten.overheid.nl/BWBR0002761/2025-07-01>

Een testament is een eenzijdige, ongerichte rechtshandeling (Boek 3, titel 2). Hier staat wat daarvan afwijkt.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)

/-! ## Wat een uiterste wilsbeschikking is (art. 4:42) -/

/-- Een beschikking die iemand voor na zijn dood wil maken (art. 4:42 lid 1). -/
@[artikel "4:42" 1]
structure BeschikkingVoorNaDeDood where
  zijdigheid : Zijdigheid := .eenzijdigOngericht
  werktPasNaOverlijden : Bool := true
  /-- Geregeld in Boek 4 of door een andere wet als uiterste wilsbeschikking aangemerkt. -/
  inWetGeregeld : Bool := true
  /-- Lid 3: in een uiterste wil opgenomen. -/
  bijUitersteWil : Bool := true
  /-- Lid 3: door de erflater zelf gemaakt, niet door een gevolmachtigde of vertegenwoordiger. -/
  persoonlijk : Bool := true
  deriving DecidableEq, Repr

/-- Art. 4:42 lid 1: is het een uiterste wilsbeschikking? -/
@[artikel "4:42" 1]
def BeschikkingVoorNaDeDood.isUitersteWilsbeschikking (b : BeschikkingVoorNaDeDood) : Bool := b.zijdigheid == .eenzijdigOngericht && b.werktPasNaOverlijden && b.inWetGeregeld

/-- Art. 4:42 lid 3: is zij op de goede manier gemaakt of herroepen? -/
@[artikel "4:42" 3]
def BeschikkingVoorNaDeDood.juistGemaakt (b : BeschikkingVoorNaDeDood) : Bool := b.isUitersteWilsbeschikking && b.bijUitersteWil && b.persoonlijk

/-- **Een zoon met een algemene volmacht kan het testament van zijn moeder niet wijzigen**, en een overeenkomst over later is geen testament. -/
theorem art4_42_volmacht : ({ persoonlijk := false } : BeschikkingVoorNaDeDood).juistGemaakt = false ∧ ({ zijdigheid := .meerzijdig } : BeschikkingVoorNaDeDood).isUitersteWilsbeschikking = false ∧
    ({} : BeschikkingVoorNaDeDood).juistGemaakt = true := by decide

/-- Art. 4:42 lid 2: "steeds eenzijdig herroepen": werkt een belofte om dat niet te doen? Zij belemmert een bevoegdheid uit Boek 4 en is dus nietig (art. 4:4 lid 1). -/
@[artikel "4:42" 2]
def art4_42_belofteNietHerroepen : Geldigheid := ({ voorOpenvallen := true, belemmertBevoegdheid := true, isOvereenkomst := true } : HandelingOverNalatenschap).geldigheid

/-- **Wie belooft zijn testament nooit te veranderen, kan het de volgende dag veranderen.** -/
theorem art4_42_belofte : art4_42_belofteNietHerroepen = .nietig := by decide

/-! ## Wilsgebreken en strijd met de goede zeden (art. 4:43–4:45) -/

/-- Een onjuiste beweegreden (art. 4:43 lid 2). -/
@[artikel "4:43" 2]
structure OnjuisteBeweegreden where
  /-- De ten onrechte veronderstelde omstandigheid staat in de uiterste wil zelf. -/
  staatInUitersteWil : Bool
  /-- Had hij het geweten, dan had hij de beschikking niet gemaakt. -/
  andersNietGemaakt : Bool
  deriving DecidableEq, Repr

/-- Een gebrek in de totstandkoming van een uiterste wilsbeschikking. -/
@[artikel "4:43" 1, artikel "4:43" 2]
inductive Wilsbeschikkingsgebrek where
  /-- Een gebrek uit Boek 3. -/
  | boek3 (g : Gebrek)
  | onjuisteBeweegreden (o : OnjuisteBeweegreden)
  deriving DecidableEq, Repr

/-- Art. 4:43: het gevolg. Misbruik van omstandigheden geeft geen vernietiging (lid 1); `bevestigd`: de erflater bevestigde de beschikking nadat de druk weg was of hij de waarheid kende (lid 3). -/
@[artikel "4:43" 1, artikel "4:43" 2, artikel "4:43" 3]
def Wilsbeschikkingsgebrek.gevolg (bevestigd : Bool) : Wilsbeschikkingsgebrek → Geldigheid
  | .boek3 .misbruikVanOmstandigheden => .geldig
  | .boek3 .bedreiging | .boek3 .bedrog => if bevestigd then .geldig else .vernietigbaar
  | .boek3 g => g.gevolg .eenzijdigOngericht
  | .onjuisteBeweegreden o => if o.staatInUitersteWil && o.andersNietGemaakt && !bevestigd then .vernietigbaar else .geldig

/-- **Een testament dat door misbruik van een zwakke positie is losgekregen, is niet aantastbaar; een schenking wel.** Tegen verzorgers en hulpverleners helpen alleen art. 4:59 en de vorm. -/
theorem art4_43_misbruik (b : Bool) : (Wilsbeschikkingsgebrek.boek3 .misbruikVanOmstandigheden).gevolg b = .geldig ∧ Gebrek.misbruikVanOmstandigheden.gevolg .meerzijdig = .vernietigbaar := by decide +revert

/-- **"Ik onterf Jan omdat hij mij bestal" is aantastbaar als het niet waar is; zonder die reden in het testament niet.** Bevestigen herstelt bedrog, maar geen stoornis: dan is het testament nietig. -/
theorem art4_43_beweegreden : (Wilsbeschikkingsgebrek.onjuisteBeweegreden ⟨true, true⟩).gevolg false = .vernietigbaar ∧ (Wilsbeschikkingsgebrek.onjuisteBeweegreden ⟨false, true⟩).gevolg false = .geldig ∧
    (Wilsbeschikkingsgebrek.boek3 .bedrog).gevolg true = .geldig ∧ (Wilsbeschikkingsgebrek.boek3 .geestelijkeStoornis).gevolg true = .nietig := by decide

/-- Waar de strijd met de goede zeden of de openbare orde zit (art. 4:44). -/
@[artikel "4:44" 1, artikel "4:44" 2]
structure Zedenstrijd where
  inhoud : Bool := false
  /-- Lid 2: de beweegreden is strijdig, staat in de uiterste wil en was beslissend. -/
  beweegredenStrijdig : Bool := false
  beweegredenVermeld : Bool := false
  beweegredenBeslissend : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:44: geldig of nietig? -/
@[artikel "4:44" 1, artikel "4:44" 2]
def Zedenstrijd.geldigheid (z : Zedenstrijd) : Geldigheid := if z.inhoud || (z.beweegredenStrijdig && z.beweegredenVermeld && z.beweegredenBeslissend) then .nietig else .geldig

/-- **Een verwerpelijk motief dat de erflater voor zich hield, tast het testament niet aan.** -/
theorem art4_44_verzwegen (b : Bool) : ({ beweegredenStrijdig := true, beweegredenBeslissend := b } : Zedenstrijd).geldigheid = .geldig ∧
    ({ beweegredenStrijdig := true, beweegredenVermeld := true, beweegredenBeslissend := true } : Zedenstrijd).geldigheid = .nietig := by cases b <;> decide

/-- Een voorwaarde of last die niet kan (art. 4:45). -/
@[artikel "4:45" 1, artikel "4:45" 2]
inductive Bijkomendbeding where
  | toegestaan
  | onmogelijk
  /-- In strijd met de goede zeden, de openbare orde of een dwingende wetsbepaling. -/
  | strijdig
  /-- Lid 2: strekt ertoe vervreemden of bezwaren uit te sluiten. -/
  | vervreemdingsverbod
  deriving DecidableEq, Repr

/-- Art. 4:45: blijft het beding staan, en blijft de beschikking geldig? `beslissend`: het beding was de beslissende beweegreden voor de beschikking. -/
@[artikel "4:45" 1, artikel "4:45" 2]
def Bijkomendbeding.gevolg (beslissend : Bool) : Bijkomendbeding → Bool × Geldigheid
  | .toegestaan => (true, .geldig)
  | .onmogelijk | .strijdig => (false, if beslissend then .nietig else .geldig)
  | .vervreemdingsverbod => (false, .geldig)

/-- **"Mijn huis is voor Anna, maar zij mag het nooit verkopen": Anna krijgt het huis en mag het verkopen**, ook als het verbod het hele doel was. Bij "op voorwaarde dat zij scheidt" kan de hele beschikking vallen. -/
theorem art4_45_verkoopverbod (b : Bool) : Bijkomendbeding.vervreemdingsverbod.gevolg b = (false, .geldig) ∧ Bijkomendbeding.strijdig.gevolg true = (false, .nietig) ∧ Bijkomendbeding.strijdig.gevolg false = (false, .geldig) := by
  cases b <;> decide

/-! ## Uitleggen en vervallen (art. 4:46–4:48) -/

/-- Waarmee een beschikking wordt uitgelegd (art. 4:46). -/
@[artikel "4:46" 1, artikel "4:46" 2, artikel "4:46" 3]
inductive Uitlegbron where
  /-- Lid 1: de verhoudingen die de wil kennelijk wil regelen en de omstandigheden waarin hij is gemaakt. -/
  | verhoudingenEnOmstandigheden
  /-- Lid 2: daden en verklaringen buiten de uiterste wil. -/
  | dadenBuitenDeWil
  /-- Lid 3: andere gegevens bij een klaarblijkelijke vergissing in een persoon of goed. -/
  | gegevensOverVergissing
  deriving DecidableEq, Repr

/-- Art. 4:46: mag deze bron worden gebruikt? `duidelijkeZin`: de beschikking heeft zonder die bron een duidelijke zin; `vergissing`: klaarblijkelijk vergist in de aanduiding, en de bedoeling is ondubbelzinnig vast te stellen. -/
@[artikel "4:46" 1, artikel "4:46" 2, artikel "4:46" 3]
def Uitlegbron.bruikbaar (duidelijkeZin vergissing : Bool) : Uitlegbron → Bool
  | .verhoudingenEnOmstandigheden => true
  | .dadenBuitenDeWil => !duidelijkeZin
  | .gegevensOverVergissing => vergissing

/-- **"Ze zei altijd dat ik het huis kreeg" helpt niet als het testament duidelijk is.** Een duidelijke vergissing in een naam wordt wel hersteld, ook als de tekst op zichzelf helder is. -/
theorem art4_46_zeZeiAltijd (v : Bool) : Uitlegbron.dadenBuitenDeWil.bruikbaar true v = false ∧ Uitlegbron.gegevensOverVergissing.bruikbaar true true = true ∧ Uitlegbron.verhoudingenEnOmstandigheden.bruikbaar true v = true := by
  cases v <;> decide

/-- Een beschikking die niet uit te voeren is (art. 4:47). -/
@[artikel "4:47"]
structure Onuitvoerbaarheid where
  blijvend : Bool
  /-- De oorzaak trad pas na het overlijden in. -/
  naOverlijden : Bool
  /-- De wet zegt het anders, of uit de uiterste wil zelf blijkt welke andere beschikking hij dan had gewild. -/
  vervangingAfTeLeiden : Bool
  deriving DecidableEq, Repr

/-- De uitkomst bij onuitvoerbaarheid. -/
@[artikel "4:47"]
inductive Beschikkingslot where
  | blijftStaan
  | vervalt
  | vervangen
  deriving DecidableEq, Repr

@[artikel "4:47"]
def Onuitvoerbaarheid.slot (o : Onuitvoerbaarheid) : Beschikkingslot := if !o.blijvend || o.naOverlijden then .blijftStaan else if o.vervangingAfTeLeiden then .vervangen else .vervalt

/-- **Brandt het schilderij voor het overlijden af, dan vervalt het legaat; daarna niet door dit artikel**, dan gelden de gewone regels over onmogelijke nakoming. -/
theorem art4_47_brand (v : Bool) : (Onuitvoerbaarheid.mk true false false).slot = .vervalt ∧ (Onuitvoerbaarheid.mk true true v).slot = .blijftStaan ∧ (Onuitvoerbaarheid.mk true false true).slot = .vervangen := by cases v <;> decide

/-- Art. 4:48: valt een van de samen geroepenen weg, dan groeien de delen van de anderen naar evenredigheid, tenzij uit de uiterste wil iets anders blijkt. Dezelfde aanwas als bij vruchtgebruik (art. 3:203 lid 2). -/
@[artikel "4:48"]
def art4_48_aanwas (over : List Nat) (weg : Nat) (testamentAnders : Bool) : List Nat := if testamentAnders then over else aanwas over weg

/-- **"Mijn huis voor Anna, Bram en Cas": sterft Cas eerder, dan delen Anna en Bram zijn deel**, ook bij ongelijke delen. -/
theorem art4_48_drie : art4_48_aanwas [30, 30] 30 false = [45, 45] ∧ art4_48_aanwas [50, 25] 25 false = [66, 33] ∧ art4_48_aanwas [30, 30] 30 true = [30, 30] := by decide

/-! ## Legaten van een bepaald goed (art. 4:49–4:51) -/

/-- Het gelegateerde goed bij het overlijden (art. 4:49). -/
@[artikel "4:49" 1, artikel "4:49" 2, artikel "4:49" 3]
structure GelegateerdGoed where
  inNalatenschap : Bool
  /-- Lid 3: de erflater had het al verkocht en moest nog leveren, en die plicht eindigde niet door zijn dood. -/
  alVerkocht : Bool := false
  /-- Uit de uiterste wil blijkt dat hij het legaat toch wilde. -/
  tochGewild : Bool := false
  /-- Lid 2: de belaste kan het goed niet krijgen, of alleen met een onevenredig grote opoffering. -/
  nietTeVerschaffen : Bool := false
  deriving DecidableEq, Repr

/-- Wat de legataris krijgt. -/
@[artikel "4:49" 1, artikel "4:49" 2]
inductive Legaatuitkomst where
  | goed
  | waarde
  | niets
  deriving DecidableEq, Repr

@[artikel "4:49" 1, artikel "4:49" 2, artikel "4:49" 3]
def GelegateerdGoed.uitkomst (g : GelegateerdGoed) : Legaatuitkomst :=
  if g.inNalatenschap && !g.alVerkocht then .goed else if !g.tochGewild then .niets else if g.nietTeVerschaffen then .waarde else .goed

/-- **Verkocht oma de piano die zij aan Anna had vermaakt, dan krijgt Anna niets, ook de opbrengst niet**, zelfs als de piano nog in de kamer staat. -/
theorem art4_49_piano (n : Bool) : ({ inNalatenschap := true, alVerkocht := true, nietTeVerschaffen := n } : GelegateerdGoed).uitkomst = .niets ∧
    ({ inNalatenschap := false, tochGewild := true, nietTeVerschaffen := true } : GelegateerdGoed).uitkomst = .waarde ∧ ({ inNalatenschap := true } : GelegateerdGoed).uitkomst = .goed := by cases n <;> decide

/-- Art. 4:50 lid 1 en 2: moet de erfgenaam een hypotheek of ander beperkt recht wegnemen voordat hij het goed levert? Alleen als de erflater dat bepaalde. -/
@[artikel "4:50" 1, artikel "4:50" 2]
def art4_50_bevrijden (erflaterBepaaltAnders : Bool) : Bool := erflaterBepaaltAnders

/-- Art. 4:50 lid 3: gaat een gelegateerde vordering op, of een beperkt recht tegenover, een erfgenaam door vermenging teniet? Alleen als het legaat wordt verworpen. -/
@[artikel "4:50" 3]
def art4_50_vermenging (legaatVerworpen : Bool) : Bool := legaatVerworpen

/-- **Wie een huis met hypotheek vermaakt krijgt, krijgt de hypotheek erbij.** En een zoon die geld van vader leende, is die schuld niet kwijt als vader haar aan een ander vermaakte. -/
theorem art4_50_hypotheek : art4_50_bevrijden false = false ∧ art4_50_bevrijden true = true ∧ art4_50_vermenging false = false ∧ art4_50_vermenging true = true := by decide

/-- Een legaat van een goed uit de huwelijksgemeenschap (art. 4:51). -/
@[artikel "4:51" 1, artikel "4:51" 2]
structure Gemeenschapslegaat where
  /-- Lid 2: de gemeenschap was nog niet ontbonden toen de beschikking werd gemaakt. -/
  gemeenschapBestondBijMaken : Bool := true
  /-- Het goed is bij de verdeling aan de andere echtgenoot of diens erfgenamen toebedeeld, of die is zelf de enige erfgenaam. -/
  naarAndereEchtgenoot : Bool
  deriving DecidableEq, Repr

/-- Art. 4:51: waarmee de erfgenamen kunnen volstaan. `none`: dit artikel geldt niet; dan art. 4:49. -/
@[artikel "4:51" 1, artikel "4:51" 2]
def Gemeenschapslegaat.volstaanMet (g : Gemeenschapslegaat) : Option Legaatuitkomst := if !g.gemeenschapBestondBijMaken then none else some (if g.naarAndereEchtgenoot then .waarde else .goed)

/-- **De man mag de caravan die van hen samen was, in zijn geheel vermaken.** Krijgt zijn vrouw hem bij de verdeling, dan krijgt de legataris de volle waarde. -/
theorem art4_51_caravan : ({ naarAndereEchtgenoot := false } : Gemeenschapslegaat).volstaanMet = some .goed ∧ ({ naarAndereEchtgenoot := true } : Gemeenschapslegaat).volstaanMet = some .waarde ∧
    ({ gemeenschapBestondBijMaken := false, naarAndereEchtgenoot := true } : Gemeenschapslegaat).volstaanMet = none := by decide

/-! ## Echtscheiding en naaste familie (art. 4:52 en 4:53) -/

/-- Art. 4:52: vervalt een beschikking ten voordele van de (aanstaande) echtgenoot? `gescheidenTafelEnBed` telt hier ook. -/
@[artikel "4:52"]
def art4_52_vervalt (gehuwdOfTrouwbeloften : Bool) (einde : Option Relatieeinde) (gescheidenTafelEnBed uitWilTegendeel : Bool) : Bool :=
  gehuwdOfTrouwbeloften && (einde.any (·.alsEchtscheiding) || gescheidenTafelEnBed) && !uitWilTegendeel

/-- **Na een scheiding erft de ex niet meer uit het oude testament, ook als niemand het aanpaste.** Een testament voor een vriendin met wie nog niets was beloofd, blijft na een later huwelijk en een scheiding wel staan. -/
theorem art4_52_ex : art4_52_vervalt true (some .echtscheiding) false false = true ∧ art4_52_vervalt false (some .echtscheiding) false false = false ∧
    art4_52_vervalt true (some .omzettingInHuwelijk) false false = false ∧ art4_52_vervalt true (some .echtscheiding) false true = false := by decide

/-- Art. 4:53: "aan mijn naaste familie", zonder meer: vermoedelijk de bloedverwanten die de wet roept, ieder naar zijn deel bij versterf. De echtgenoot is geen bloedverwant. -/
@[artikel "4:53"]
def art4_53_verdeling (bedrag : Nat) (geroepen : List Erfhoofd) : List Nat := art4_11_erfdelen bedrag (geroepen.filter (·.band != .echtgenoot))

/-- **"Aan mijn naaste familie" sluit de weduwe uit**: de twee kinderen delen het samen; en een halfbroer krijgt de helft van wat een volle broer krijgt. -/
theorem art4_53_naasteFamilie : art4_53_verdeling 900 [⟨.echtgenoot, false⟩, ⟨.kind, false⟩, ⟨.kind, false⟩] = [450, 450] ∧ art4_53_verdeling 900 [⟨.broerOfZus, false⟩, ⟨.broerOfZus, true⟩] = [600, 300] := by decide

/-! ## Termijnen om te vernietigen (art. 4:54) -/

/-- Wat iemand wanneer te weten kwam (art. 4:54). -/
@[artikel "4:54" 1, artikel "4:54" 2]
structure Testamentkennis where
  dood : Option Dag := none
  uitersteWil : Option Dag := none
  vernietigingsgrond : Option Dag := none
  deriving DecidableEq, Repr

private def laatste : Option Dag → Option Dag → Option Dag
  | some a, some b => some (max a b)
  | _, _ => none

/-- Art. 4:54 lid 1: de vordering verjaart een jaar nadat hij alles wist. -/
@[artikel "4:54" 1]
def Testamentkennis.verjaring (k : Testamentkennis) : Option Dag := (laatste (laatste k.dood k.uitersteWil) k.vernietigingsgrond).map (jarenLater · 1)

/-- Art. 4:54 lid 2: de bevoegdheid vervalt uiterlijk drie jaar nadat hij van de dood en de uiterste wil wist, ook als hij de grond niet kende. Als verweer (art. 3:51 lid 3) blijft het beroep mogelijk. -/
@[artikel "4:54" 2]
def Testamentkennis.verval (k : Testamentkennis) : Option Dag := (laatste k.dood k.uitersteWil).map (jarenLater · 3)

/-- De laatste dag om zelf te vernietigen. -/
@[artikel "4:54" 1, artikel "4:54" 2, artikel "4:110"]
def Testamentkennis.laatsteDag (k : Testamentkennis) : Option Dag := eerste k.verjaring k.verval

/-- **Komt het bedrog pas na vier jaar uit, dan is het voor een testament te laat; bij een koop niet** (art. 3:52). -/
theorem art4_54_bedrog : let k : Testamentkennis := { dood := some (Datum.nr ⟨2020, 5, 1⟩), uitersteWil := some (Datum.nr ⟨2020, 6, 1⟩), vernietigingsgrond := some (Datum.nr ⟨2024, 6, 1⟩) }
    k.laatsteDag = some (Datum.nr ⟨2023, 6, 1⟩) ∧ (Vernietigingsgrond.bedrogDwalingOfBenadeling k.vernietigingsgrond).laatsteDag = some (Datum.nr ⟨2027, 6, 1⟩) := by decide +kernel

/-- Wie nooit van het testament hoorde, raakt zijn recht niet kwijt. -/
theorem art4_54_onbekend (d g : Option Dag) : (Testamentkennis.mk d none g).laatsteDag = none := by
  cases d <;> cases g <;> rfl

end Wetgeving.BurgerlijkWetboek
