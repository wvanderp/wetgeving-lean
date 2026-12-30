import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Kapitaalvennootschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Verenigingsbestuur
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Evenredig
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Verrekening

/-!
# Burgerlijk Wetboek Boek 2, titel 3: coöperatie en onderlinge waarborgmaatschappij (art. 2:53a–2:63)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Wat een coöperatie en een onderlinge zijn (art. 2:53), staat in `Boek2/Rechtsvormen.lean`; de raad van commissarissen bij de grote coöperatie in
`Boek2/CooperatieToezicht.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Het verenigingsrecht geldt, met twee uitzonderingen (art. 2:53a) -/

/-- De bepalingen van titel 2 die art. 2:53a lid 1 uitzondert. -/
@[artikel "2:53a" 1]
inductive Verenigingsbepaling where
  /-- Art. 2:26 lid 3: "Een vereniging mag geen winst onder haar leden verdelen." -/
  | winstverbod
  /-- Art. 2:44 lid 2: registergoederen en zekerheid voor anderen alleen als de statuten het toelaten. -/
  | bijzondereOvereenkomsten
  /-- Elke andere bepaling van titel 2. -/
  | andere
  deriving DecidableEq, Repr

/-- Art. 2:53a lid 1 en 2:26 lid 3: de bepaling geldt voor deze rechtsvorm. `titel3Anders`: titel 3 wijkt ervan af. -/
@[artikel "2:53a" 1, artikel "2:26" 3]
def Verenigingsbepaling.geldt (b : Verenigingsbepaling) (titel3Anders : Bool) : Rechtsvorm → Bool
  | .vereniging => true
  | .cooperatie | .onderlingeWaarborgmaatschappij => b == .andere && !titel3Anders
  | _ => false

/-- Art. 2:53a lid 1: mag het bestuur deze overeenkomst sluiten? De beperking van art. 2:44 lid 2 telt alleen waar zij geldt. -/
@[artikel "2:53a" 1]
def art2_53a_bestuursbevoegdheid (r : Rechtsvorm) (bijzonder statutairToegekend binnenBeperkingen : Bool) : Bool :=
  (art2_44_bestuursbevoegdheid (bijzonder && Verenigingsbepaling.bijzondereOvereenkomsten.geldt false r) statutairToegekend binnenBeperkingen false).1

/-- **Een coöperatie mag winst uitkeren en zonder toestemming in de statuten een pand kopen; een vereniging mag dat allebei niet.** -/
theorem art2_53a_verschil : Verenigingsbepaling.winstverbod.geldt false .vereniging = true ∧ Verenigingsbepaling.winstverbod.geldt false .cooperatie = false ∧
    Verenigingsbepaling.andere.geldt false .onderlingeWaarborgmaatschappij = true ∧ Verenigingsbepaling.andere.geldt true .cooperatie = false ∧
    art2_53a_bestuursbevoegdheid .cooperatie true false true = true ∧ art2_53a_bestuursbevoegdheid .vereniging true false true = false ∧
    art2_53a_bestuursbevoegdheid .cooperatie true false false = false := by decide

/-- Art. 2:53a lid 2: de regels over het bezoldigingsbeleid van art. 2:135 gelden ook hier. -/
@[artikel "2:53a" 2]
def art2_53a_lid2_bezoldigingsbeleid (r : Rechtsvorm) (bankZonderVrijstelling verzekeringsmaatschappij : Bool) : Bool :=
  (r == .cooperatie && bankZonderVrijstelling) || (r == .onderlingeWaarborgmaatschappij && verzekeringsmaatschappij)

vereist WetOpHetFinancieelToezicht art "3:111" lid 1 voor art2_53a_lid2_bezoldigingsbeleid omdat "vrijstelling van een coöperatieve bank"
vereist BurgerlijkWetboek art "2:415" voor art2_53a_lid2_bezoldigingsbeleid omdat "wat een bank is"
vereist BurgerlijkWetboek art "2:427" voor art2_53a_lid2_bezoldigingsbeleid omdat "wat een verzekeringsmaatschappij is"

/-- **Alleen de coöperatieve bank en de onderlinge verzekeraar moeten een beloningsbeleid voorleggen**, een zuivelcoöperatie niet. -/
theorem art2_53a_lid2_wie (r : Rechtsvorm) : art2_53a_lid2_bezoldigingsbeleid r true true = true ↔ r = .cooperatie ∨ r = .onderlingeWaarborgmaatschappij := by
  cases r <;> decide

/-! ## Oprichting, naam en aansprakelijkheid (art. 2:54–2:56) -/

/-- Wat de leden volgens de statuten bijdragen in een tekort (art. 2:55 en 2:56 lid 1). -/
@[artikel "2:55" 1, artikel "2:56" 1]
inductive Bijdrageregeling where
  | wettelijk
  /-- Tot een maximum per lid. -/
  | beperkt (maximum : Nat)
  | uitgesloten
  deriving DecidableEq, Repr

/-- De letters aan het slot van de naam. -/
@[artikel "2:54" 2, artikel "2:56" 1]
inductive Naamletters where
  /-- W.A.: wettelijke aansprakelijkheid. -/ | wa
  /-- B.A.: beperkte aansprakelijkheid. -/ | ba
  /-- U.A.: uitsluiting van aansprakelijkheid. -/ | ua
  deriving DecidableEq, Repr

/-- Art. 2:56 lid 1: de letters die bij de regeling horen. -/
@[artikel "2:56" 1]
def Bijdrageregeling.letters : Bijdrageregeling → Naamletters
  | .wettelijk => .wa
  | .beperkt _ => .ba
  | .uitgesloten => .ua

/-- De naam van een coöperatie of onderlinge. -/
@[artikel "2:54" 2]
structure Ledennaam where
  cooperatief : Bool := false
  onderling : Bool := false
  wederkerig : Bool := false
  letters : Option Naamletters := none
  deriving DecidableEq, Repr

/-- Art. 2:54 lid 2: het verplichte woord staat in de naam, en de juiste letters staan aan het slot. -/
@[artikel "2:54" 2]
def Ledennaam.voldoet (n : Ledennaam) (r : Rechtsvorm) (b : Bijdrageregeling) : Bool :=
  (match r with
    | .cooperatie => n.cooperatief
    | .onderlingeWaarborgmaatschappij => n.onderling || n.wederkerig
    | _ => false) && n.letters == some b.letters

/-- Art. 2:54 lid 1 en 2:4 lid 1: zij ontstaat door een meerzijdige rechtshandeling bij notariële akte. -/
@[artikel "2:54" 1]
def art2_54_lid1_ontstaat (meerzijdig akteOndertekend : Bool) : Bool := meerzijdig && art2_4_ontstaan true akteOndertekend false false

/-- Art. 2:56 lid 1: wat een lid ten hoogste betaalt van zijn aandeel in het tekort. Uitsluiting en maximum helpen hem alleen als de bijbehorende letters in de naam staan. -/
@[artikel "2:56" 1]
def Bijdrageregeling.teBetalen (b : Bijdrageregeling) (n : Ledennaam) (aandeel : Nat) : Nat :=
  if n.letters != some b.letters then aandeel else match b with
    | .wettelijk => aandeel
    | .beperkt m => min m aandeel
    | .uitgesloten => 0

/-- **Zonder "U.A." achter de naam betaalt het lid toch mee**, wat de statuten ook uitsluiten. Met de letters betaalt het niets, en bij "B.A." tot het maximum. -/
theorem art2_56_letters (a m : Nat) : Bijdrageregeling.uitgesloten.teBetalen { cooperatief := true } a = a ∧
    Bijdrageregeling.uitgesloten.teBetalen { cooperatief := true, letters := some .ua } a = 0 ∧
    (Bijdrageregeling.beperkt m).teBetalen { cooperatief := true, letters := some .ba } a = min m a ∧
    (Bijdrageregeling.beperkt m).teBetalen { cooperatief := true, letters := some .ua } a = a := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- **Een onderlinge heet onderling of wederkerig, een coöperatie coöperatief**, en de letters moeten kloppen met de statuten. Een overeenkomst zonder notaris levert er geen op. -/
theorem art2_54_naam : Ledennaam.voldoet { cooperatief := true, letters := some .ua } .cooperatie .uitgesloten = true ∧
    Ledennaam.voldoet { cooperatief := true, letters := some .ua } .cooperatie (.beperkt 100) = false ∧
    Ledennaam.voldoet { cooperatief := true, letters := some .wa } .onderlingeWaarborgmaatschappij .wettelijk = false ∧
    Ledennaam.voldoet { wederkerig := true, letters := some .wa } .onderlingeWaarborgmaatschappij .wettelijk = true ∧
    Ledennaam.voldoet { onderling := true, letters := some .wa } .onderlingeWaarborgmaatschappij .wettelijk = true ∧
    Ledennaam.voldoet { onderling := true } .onderlingeWaarborgmaatschappij .wettelijk = false ∧
    art2_54_lid1_ontstaat true false = false ∧ art2_54_lid1_ontstaat false true = false ∧ art2_54_lid1_ontstaat true true = true := by decide

/-- **Op een factuur moet de hele naam staan, met de letters; in een reclame hoeft dat niet.** -/
theorem art2_56_lid2_reclame (u : Uiting) : u.volledigeNaam = false ↔ u = .telegramOfReclame := by cases u <;> decide

/-- Een lid of oud-lid bij de ontbinding. -/
@[artikel "2:55" 1, artikel "2:55" 2]
structure Tekortlid where
  /-- "de in de statuten aangegeven maatstaf", bijvoorbeeld de geleverde liters melk. -/
  maatstaf : Nat := 0
  /-- De dag waarop het lidmaatschap eindigde; `none`: hij is nog lid. -/
  geeindigd : Option Dag := none
  /-- Op hem kan zijn aandeel worden verhaald, en de vereffenaars zien daar niet van af. -/
  verhaalbaar : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:55 lid 1: hij is aansprakelijk: nog lid, of minder dan een jaar weg (of langer, als de statuten dat bepalen). Bij ontbinding door insolventie telt de dag van de
faillietverklaring. -/
@[artikel "2:55" 1]
def Tekortlid.aansprakelijk (l : Tekortlid) (ontbonden : Dag) (failliet : Option Dag) (statutenJaren : Nat) : Bool :=
  l.geeindigd.all fun g => decide (failliet.getD ontbonden < Kalender.jarenLater g (max 1 statutenJaren))

/-- Art. 2:55 lid 1–3: ieders deel van het tekort: naar de maatstaf uit de statuten of anders gelijk, waarbij het deel van wie niet kan betalen naar evenredigheid over de
anderen gaat. -/
@[artikel "2:55" 1, artikel "2:55" 2, artikel "2:55" 3]
def art2_55_omslag (tekort : Nat) (maatstafInStatuten : Bool) (leden : List Tekortlid) : List Nat :=
  evenredig tekort (leden.map fun l => if !l.verhaalbaar then 0 else if maatstafInStatuten then l.maatstaf else 1)

/-- Art. 2:55 lid 3, laatste zin: staat de vereffening onder wettelijk toezicht, dan mogen de vereffenaars alleen met machtiging van verhaal afzien. -/
@[artikel "2:55" 3]
def art2_55_lid3_magAfzien (geenBateTeVerwachten onderToezicht machtiging : Bool) : Bool := geenBateTeVerwachten && (!onderToezicht || machtiging)

/-- Art. 2:55 lid 4: wat een lid direct moet betalen: zijn aandeel in het geraamde tekort "vermeerderd met 50 ten honderd, of zoveel minder als de vereffenaars voldoende
achten". `opslag`: het percentage dat de vereffenaars kiezen. -/
@[artikel "2:55" 4]
def art2_55_lid4_voorschot (geraamdAandeel opslag : Nat) : Nat := geraamdAandeel * (100 + min opslag 50) / 100

/-- Art. 2:55 lid 5: een lid mag deze schuld niet verrekenen, ook niet als art. 6:127 dat verder toelaat. -/
@[artikel "2:55" 5]
def art2_55_lid5_magVerrekenen (t : Tegenvordering) (schuldUitTekort : Bool) : Bool := t.magVerrekenen && !schuldUitTekort

/-- **De omslag brengt nooit meer op dan het tekort.** -/
theorem art2_55_nietMeer (t : Nat) (m : Bool) (ls : List Tekortlid) : (art2_55_omslag t m ls).sum ≤ t := evenredig_nietMeer _ _

/-- **Kan één lid niet betalen, dan betalen de anderen zijn deel.** Drie gelijke leden dragen ieder 300 van een tekort van 900; valt er een uit, dan is het 450. Zonder maatstaf telt
ieder even zwaar, met een maatstaf naar gebruik. -/
theorem art2_55_uitvaller : art2_55_omslag 900 false [{}, {}, {}] = [300, 300, 300] ∧ art2_55_omslag 900 false [{}, {}, { verhaalbaar := false }] = [450, 450, 0] ∧
    art2_55_omslag 900 true [{ maatstaf := 1 }, { maatstaf := 2 }] = [300, 600] ∧ art2_55_omslag 900 true [{ maatstaf := 1 }, { maatstaf := 2, verhaalbaar := false }] = [900, 0] ∧
    art2_55_lid3_magAfzien true true false = false ∧ art2_55_lid3_magAfzien true false false = true ∧ art2_55_lid3_magAfzien false true true = false := by decide

/-- **Weglopen voor de storm helpt als je er een vol jaar eerder bij bent.** Wie op 1 maart 2025 opzegde, is op 28 februari 2026 nog aansprakelijk en op 1 maart 2026 niet meer; bij
een faillissement telt de dag van de faillietverklaring, en de statuten kunnen de termijn alleen langer maken. -/
theorem art2_55_lid1_jaar : let l : Tekortlid := { geeindigd := some (Datum.nr ⟨2025, 3, 1⟩) }
    l.aansprakelijk (Datum.nr ⟨2026, 2, 28⟩) none 1 = true ∧ l.aansprakelijk (Datum.nr ⟨2026, 3, 1⟩) none 1 = false ∧ l.aansprakelijk (Datum.nr ⟨2026, 3, 1⟩) none 2 = true ∧
    l.aansprakelijk (Datum.nr ⟨2026, 2, 28⟩) none 0 = true ∧ l.aansprakelijk (Datum.nr ⟨2027, 3, 1⟩) (some (Datum.nr ⟨2025, 9, 1⟩)) 1 = true ∧
    ({} : Tekortlid).aansprakelijk (Datum.nr ⟨2027, 3, 1⟩) none 1 = true := by decide +kernel

/-- **Het voorschot is hooguit anderhalf keer het geraamde aandeel, en wegstrepen tegen een eigen vordering kan niet.** -/
theorem art2_55_voorschot (a o : Nat) (t : Tegenvordering) : art2_55_lid4_voorschot a o ≤ a * 150 / 100 ∧ art2_55_lid4_voorschot 200 80 = 300 ∧ art2_55_lid4_voorschot 200 10 = 220 ∧
    art2_55_lid5_magVerrekenen t true = false ∧ art2_55_lid5_magVerrekenen t false = t.magVerrekenen := by
  refine ⟨Nat.div_le_div_right (Nat.mul_le_mul_left a (by omega)), by decide, by decide, by simp [art2_55_lid5_magVerrekenen], by simp [art2_55_lid5_magVerrekenen]⟩

/-! ## De jaarrekening (art. 2:58) -/

/-- Art. 2:58 lid 1: de laatste dag voor het opmaken en ter inzage leggen (zes maanden, met hooguit vier maanden uitstel) en de laatste dag voor de vergadering die de
jaarrekening vaststelt (een maand later). -/
@[artikel "2:58" 1]
def art2_58_termijnen (eindeBoekjaar : Dag) (verlening : Nat) (bijzondereOmstandigheden : Bool) : Dag × Dag :=
  let opmaak := opmaakUiterlijk eindeBoekjaar 6 4 verlening bijzondereOmstandigheden
  (opmaak, Kalender.maandenLater opmaak 1)

/-- De jaarstukken van een coöperatie of onderlinge. -/
@[artikel "2:58" 1, artikel "2:58" 2, artikel "2:58" 3]
structure Ledenjaarstukken where
  ondertekendDoorAllen : Bool
  /-- "onder opgave van reden melding gemaakt" van een ontbrekende handtekening. -/
  redenOntbrekendGemeld : Bool := false
  /-- Het bestuursverslag ligt ook ter inzage. -/
  metBestuursverslag : Bool := true
  /-- Vanaf de oproep op kantoor aanwezig, en de leden krijgen kosteloos een afschrift. -/
  vanafOproepMetGratisAfschrift : Bool := true
  /-- Een groepsmaatschappij die art. 2:403 gebruikt. -/
  groepsvrijstelling : Bool := false
  overigeGegevens : List OverigGegeven := []
  deriving DecidableEq, Repr

/-- Art. 2:58 lid 1–3 en 2:396 lid 7: de stukken voldoen. Het bestuursverslag mag ontbreken bij een kleine rechtspersoon of met de groepsvrijstelling. -/
@[artikel "2:58" 1, artikel "2:58" 2, artikel "2:58" 3]
def Ledenjaarstukken.voldoen (s : Ledenjaarstukken) (g : Grootte) : Bool :=
  (s.ondertekendDoorAllen || s.redenOntbrekendGemeld) && (s.metBestuursverslag || g == .klein || s.groepsvrijstelling) && s.vanafOproepMetGratisAfschrift &&
    [OverigGegeven.accountantsverklaring, .winstbestemming, .bijdrageInTekort].all fun o => !o.verplicht .cooperatie g || s.overigeGegevens.contains o

/-- Art. 2:58 lid 1: is een kascommissie nodig (art. 2:48 lid 2), en houdt vaststelling kwijting van een bestuurder of commissaris in? -/
@[artikel "2:58" 1]
def art2_58_vaststelling (raadAanwezig : Bool) (verklaring : Option Controleverklaring) (kwijtingApartVerleend : Bool) : Bool × Bool :=
  (!art2_48_kascommissie raadAanwezig verklaring 0 false false false, kwijtingApartVerleend)

vereist BurgerlijkWetboek art "2:403" voor Ledenjaarstukken.voldoen omdat "art. 2:58 lid 1: de groepsvrijstelling"

/-- Art. 2:58 lid 5: de minister kan ontheffing geven, op verzoek en om gewichtige redenen. De regels over een beschikking van rechtswege (afdeling 4.1.3.3 Awb) gelden, net als
bij art. 2:49 lid 6. -/
@[artikel "2:58" 5]
def art2_58_ontheffing (verzocht gewichtigeRedenen : Bool) : Bool := art2_49_ontheffingMogelijk verzocht gewichtigeRedenen

vereist AlgemeneWetBestuursrecht art "4:20b" voor art2_58_ontheffing omdat "art. 2:58 lid 5: afdeling 4.1.3.3 over een beschikking van rechtswege"

/-- **Een coöperatie heeft dezelfde termijnen als een grote vereniging.** Een klein bedrijf in de vorm van een coöperatie moet er dus aan voldoen waar een kleine vereniging alleen
art. 2:48 heeft. -/
theorem art2_58_alsVereniging (f : Ondernemingsfeiten) (e v : Nat) (b : Bool) (h : art2_360_titel9 f .vereniging = true) :
    art2_49_termijnen f e v b = some (art2_58_termijnen e v b) := by
  simp [art2_49_termijnen, art2_58_termijnen, opmaakUiterlijk, h]

/-- **Over 2025 is 30 juni 2026 de laatste dag, met uitstel 31 oktober**, ook als de vergadering vijf maanden gunt. Zonder bijzondere omstandigheden is er geen uitstel. -/
theorem art2_58_kalender : let e := art2_10a_eindeBoekjaar 2025 none
    art2_58_termijnen e 0 false = (Datum.nr ⟨2026, 6, 30⟩, Datum.nr ⟨2026, 7, 30⟩) ∧ art2_58_termijnen e 5 true = (Datum.nr ⟨2026, 10, 31⟩, Datum.nr ⟨2026, 11, 30⟩) ∧
    art2_58_termijnen e 4 false = art2_58_termijnen e 0 false := by decide +kernel

/-- **Weigert een bestuurder te tekenen, dan moet erbij staan waarom.** Een middelgrote coöperatie kan niet zonder bestuursverslag en overige gegevens, een kleine wel. Zonder raad en
zonder accountant is een kascommissie nodig, en wie de cijfers goedkeurt, scheldt niemand iets kwijt. -/
theorem art2_58_stukken : Ledenjaarstukken.voldoen { ondertekendDoorAllen := false } .klein = false ∧
    Ledenjaarstukken.voldoen { ondertekendDoorAllen := false, redenOntbrekendGemeld := true, metBestuursverslag := false } .klein = true ∧
    Ledenjaarstukken.voldoen { ondertekendDoorAllen := true } .middelgroot = false ∧
    Ledenjaarstukken.voldoen { ondertekendDoorAllen := true, metBestuursverslag := false, overigeGegevens := [.accountantsverklaring, .winstbestemming, .bijdrageInTekort] } .middelgroot = false ∧
    Ledenjaarstukken.voldoen { ondertekendDoorAllen := true, overigeGegevens := [.accountantsverklaring, .winstbestemming, .bijdrageInTekort] } .middelgroot = true ∧
    Ledenjaarstukken.voldoen { ondertekendDoorAllen := true, vanafOproepMetGratisAfschrift := false } .klein = false ∧
    art2_58_vaststelling false none false = (true, false) ∧ art2_58_vaststelling true none false = (false, false) ∧ art2_58_ontheffing true false = false := by decide

/-! ## Overeenkomsten met de leden en uittreden (art. 2:59 en 2:60) -/

/-- Een wijziging door de coöperatie van een overeenkomst met haar leden. -/
@[artikel "2:59" 1, artikel "2:59" 2]
structure Wijzigingsbesluit where
  /-- De overeenkomst hoort bij het bedrijf van de coöperatie, zoals een leveringscontract. -/
  inUitoefeningBedrijf : Bool := true
  /-- De bevoegdheid is "in de overeenkomst op duidelijke wijze" voorbehouden. -/
  duidelijkInOvereenkomst : Bool := false
  /-- De overeenkomst verwijst alleen naar "statuten, reglementen, algemene voorwaarden of dergelijke". -/
  alleenVerwijzing : Bool := false
  schriftelijkMeegedeeld : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:59: de rechtspersoon kan zich tegenover het lid op de wijziging beroepen. -/
@[artikel "2:59" 1, artikel "2:59" 2]
def Wijzigingsbesluit.werkt (w : Wijzigingsbesluit) : Bool :=
  !w.inUitoefeningBedrijf || (w.duidelijkInOvereenkomst && !w.alleenVerwijzing && w.schriftelijkMeegedeeld)

/-- **Een meerderheid in de ledenvergadering kan de melkprijs in lopende contracten niet verlagen**, ook niet als het contract naar het reglement verwijst. Staat het voorbehoud
duidelijk in het contract, dan moet het lid de wijziging nog op papier krijgen. -/
theorem art2_59_melkprijs : Wijzigingsbesluit.werkt { alleenVerwijzing := true, duidelijkInOvereenkomst := true } = false ∧ Wijzigingsbesluit.werkt {} = false ∧
    Wijzigingsbesluit.werkt { duidelijkInOvereenkomst := true, schriftelijkMeegedeeld := false } = false ∧ Wijzigingsbesluit.werkt { duidelijkInOvereenkomst := true } = true := by decide

/-- Art. 2:60: een voorwaarde aan uittreding, zoals een uittreegeld. `geoorloofd`: het bedrag dat past bij doel en strekking van de coöperatie en de vrijheid van uittreding in stand
laat (oordeel). Wat verder gaat, is "in zoverre voor niet geschreven". -/
@[artikel "2:60"]
def art2_60_uittreegeld (inStatuten : Bool) (bedongen geoorloofd : Nat) : Nat := if inStatuten then min bedongen geoorloofd else 0

/-- **Een te hoog uittreegeld wordt lager, maar verdwijnt niet.** Alleen als de statuten zwijgen, is het nul. -/
theorem art2_60_matigen (b g : Nat) : art2_60_uittreegeld true b g ≤ g ∧ (b ≤ g → art2_60_uittreegeld true b g = b) ∧ (g < b → art2_60_uittreegeld true b g = g) ∧
    art2_60_uittreegeld false b g = 0 := by simp [art2_60_uittreegeld]; omega

/-! ## Als de leden kunnen moeten bijbetalen (art. 2:61) -/

/-- Art. 2:61, aanhef: de strengere regels gelden voor de coöperatie die niet elke bijdrageplicht uitsloot. -/
@[artikel "2:61"]
def art2_61_geldt (r : Rechtsvorm) (b : Bijdrageregeling) : Bool := r == .cooperatie && b != .uitgesloten

/-- Art. 2:61 onder a: het lid kan zijn lidmaatschap ook zonder schriftelijke aanvraag en toelating bewijzen. Aanvraag, antwoord en lidnummer zijn wel voorgeschreven. Uitkomst:
(procedure gevolgd, bewijs van lidmaatschap mogelijk). -/
@[artikel "2:61"]
def art2_61_a_toelating (schriftelijkAangevraagd schriftelijkBericht nummerMeegedeeld toegelaten : Bool) : Bool × Bool :=
  (schriftelijkAangevraagd && schriftelijkBericht && (!toegelaten || nummerMeegedeeld), toegelaten)

/-- Art. 2:61 onder b: het bestuur moet de aanvraag op deze dag nog hebben: ten minste tien jaar, behalve als het lidmaatschap blijkt uit een ondertekende en gedagtekende
verklaring in de administratie. -/
@[artikel "2:61"]
def art2_61_b_bewaren (aangevraagd : Dag) (verklaringInAdministratie : Bool) (op : Dag) : Bool :=
  !verklaringInAdministratie && decide (aangevraagd ≤ op ∧ op ≤ Kalender.jarenLater aangevraagd 10)

/-- Hoe een lid opzegt. -/
@[artikel "2:61"]
inductive Ledenopzegging where
  /-- "bij een afzonderlijk geschrift" -/
  | afzonderlijkGeschrift
  /-- Een ondertekende, gedagtekende verklaring in de administratie. -/
  | verklaringInAdministratie
  /-- Bijvoorbeeld mondeling, of in een brief over iets anders. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 2:61 onder c: de vorm is goed; en het lid mag de opzegging op kosten van de coöperatie bij deurwaardersexploot herhalen als het bestuur haar niet binnen veertien dagen
schriftelijk erkende. -/
@[artikel "2:61"]
def Ledenopzegging.gevolg (o : Ledenopzegging) (opgezegd : Dag) (erkend : Option Dag) (vandaag : Dag) : Bool × Bool :=
  let goed := o != .anders
  (goed, goed && !binnenTermijn opgezegd (.dagen 14) erkend && (AlgemeneTermijnenwet.einddag opgezegd (.dagen 14)).any (· < vandaag))

/-- Art. 2:61 onder d: het bestuur werkte de ledenlijst bij het handelsregister bij binnen een maand na het boekjaar, met een opgave van de wijzigingen of, als de Kamer van
Koophandel dat nodig vindt, een nieuwe lijst. -/
@[artikel "2:61"]
def art2_61_d_ledenlijst (bijInschrijvingNeergelegd kamerWilNieuweLijst nieuweLijst : Bool) (eindeBoekjaar : Dag) (opgave : Option Dag) : Bool :=
  bijInschrijvingNeergelegd && binnenTermijn eindeBoekjaar (.maanden 1) opgave && (!kamerWilNieuweLijst || nieuweLijst)

/-- **Hoe meer een lid kan verliezen, hoe zorgvuldiger de papieren.** Een U.A.-coöperatie hoeft geen ledenlijst te deponeren, een B.A.-coöperatie wel; een onderlinge valt er buiten.
-/
theorem art2_61_wie (m : Nat) : art2_61_geldt .cooperatie .uitgesloten = false ∧ art2_61_geldt .cooperatie (.beperkt m) = true ∧ art2_61_geldt .cooperatie .wettelijk = true ∧
    art2_61_geldt .onderlingeWaarborgmaatschappij .wettelijk = false := ⟨rfl, rfl, rfl, rfl⟩

/-- **Mondeling opzeggen telt niet, en wie geen ontvangstbevestiging krijgt, stuurt na twee weken de deurwaarder.** De ledenlijst over 2025 moet uiterlijk maandag 2 februari 2026
binnen zijn, omdat 31 januari een zaterdag is. Een ontbrekend formulier maakt iemand niet minder lid. -/
theorem art2_61_papieren : let d := Datum.nr ⟨2026, 9, 1⟩; let e := art2_10a_eindeBoekjaar 2025 none
    Ledenopzegging.anders.gevolg d none (d + 30) = (false, false) ∧ Ledenopzegging.afzonderlijkGeschrift.gevolg d none (d + 15) = (true, true) ∧
    Ledenopzegging.afzonderlijkGeschrift.gevolg d none (d + 14) = (true, false) ∧ Ledenopzegging.verklaringInAdministratie.gevolg d (some (d + 14)) (d + 30) = (true, false) ∧
    art2_61_d_ledenlijst true false false e (some (Datum.nr ⟨2026, 2, 2⟩)) = true ∧ art2_61_d_ledenlijst true false false e (some (Datum.nr ⟨2026, 2, 3⟩)) = false ∧
    art2_61_d_ledenlijst true true false e (some e) = false ∧ art2_61_d_ledenlijst false false true e (some e) = false ∧
    art2_61_a_toelating false false false true = (false, true) ∧ art2_61_a_toelating true true false true = (false, true) ∧ art2_61_a_toelating true true false false = (true, false) ∧
    art2_61_b_bewaren d false (Datum.nr ⟨2036, 9, 1⟩) = true ∧ art2_61_b_bewaren d false (Datum.nr ⟨2036, 9, 2⟩) = false ∧ art2_61_b_bewaren d true d = false := by decide +kernel

/-! ## De onderlinge waarborgmaatschappij (art. 2:62) -/

/-- Iemand met een of meer verzekeringen bij een onderlinge. -/
@[artikel "2:62"]
structure Verzekerde where
  /-- Het aantal lopende overeenkomsten waarbij hij verzekeringnemer is. -/
  lopend : Nat
  /-- De onderlinge mag ook niet-leden verzekeren en laat deze verzekerde buiten het lidmaatschap. -/
  alsNietLid : Bool := false
  /-- Wat de statuten bepalen over het einde van het lidmaatschap: `some n`: het eindigt al als er nog `n` overeenkomsten lopen. -/
  statutenEindeBij : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 2:62 onder a en b: hij is van rechtswege lid zolang er een verzekering loopt, behalve waar de statuten het anders regelen. -/
@[artikel "2:62"]
def Verzekerde.lid (v : Verzekerde) (statutenLatenNietLedenToe : Bool) : Bool := decide (v.statutenEindeBij.getD 0 < v.lopend) && !(v.alsNietLid && statutenLatenNietLedenToe)

/-- Art. 2:62 onder b, tweede zin: gaat de verzekering over op een ander, dan gaat het lidmaatschap mee, behoudens de statuten. Uitkomst: het aantal overeenkomsten van de oude en
van de nieuwe. -/
@[artikel "2:62"]
def Verzekerde.draagtOver (oud nieuw : Verzekerde) (aantal : Nat) : Verzekerde × Verzekerde :=
  ({ oud with lopend := oud.lopend - aantal }, { nieuw with lopend := nieuw.lopend + min aantal oud.lopend })

/-- **Wie een verzekering sluit bij een onderlinge, wordt vanzelf lid, en blijft dat tot de laatste polis eindigt.** Neemt de koper van een boerderij de polis over, dan wordt hij lid. -/
theorem art2_62_polis (n : Nat) : Verzekerde.lid { lopend := n + 1 } false = true ∧ Verzekerde.lid { lopend := 0 } false = false ∧
    Verzekerde.lid { lopend := n + 1, alsNietLid := true } false = true ∧ Verzekerde.lid { lopend := n + 1, alsNietLid := true } true = false ∧
    ((Verzekerde.draagtOver { lopend := 1 } { lopend := 0 } 1).1.lid false = false ∧ (Verzekerde.draagtOver { lopend := 1 } { lopend := 0 } 1).2.lid false = true) ∧
    Verzekerde.lid { lopend := 1, statutenEindeBij := some 1 } false = false := by simp [Verzekerde.lid, Verzekerde.draagtOver]

/-- Art. 2:62 onder c: deze bepaling over aandelen in een nv geldt ook als het waarborgkapitaal van een onderlinge in aandelen is verdeeld. `letter`: het toevoegsel van het
artikelnummer; "79-89" en "90-92" omvatten ook de artikelen met een letter daartussen, dus tot en met 2:89 en 2:92 zelf. -/
@[artikel "2:62"]
def art2_62_c_geldt (waarborgkapitaalInAandelen : Bool) (nummer : Nat) (letter : String) (lid : Nat) : Bool :=
  waarborgkapitaalInAandelen && (decide (79 ≤ nummer ∧ nummer ≤ 88) || (nummer == 89 && letter == "") || decide (90 ≤ nummer ∧ nummer ≤ 91) || (nummer == 92 && letter == "") ||
    (nummer == 95 && letter == "") || (nummer == 96 && letter == "" && lid == 1) || (nummer == 98 && letter == "" && (lid == 1 || lid == 6)) ||
    (nummer == 98 && letter == "c" && (lid == 1 || lid == 2)))

/-- **De onderlinge mag geen niet-volgestorte eigen aandelen verkrijgen, maar de vermogenstoets van art. 2:98 lid 2 geldt voor haar niet.** Het verbod om eigen aandelen te nemen
(art. 2:95) geldt wel, de uitkoop van art. 2:92a niet. -/
theorem art2_62_c_grenzen : art2_62_c_geldt true 98 "" 1 = true ∧ art2_62_c_geldt true 98 "" 2 = false ∧ art2_62_c_geldt true 95 "" 2 = true ∧ art2_62_c_geldt true 92 "a" 1 = false ∧
    art2_62_c_geldt true 86 "c" 1 = true ∧ art2_62_c_geldt true 89 "a" 1 = false ∧ art2_62_c_geldt true 96 "" 2 = false ∧ art2_62_c_geldt true 98 "c" 3 = false ∧
    art2_62_c_geldt true 78 "a" 1 = false ∧ art2_62_c_geldt true 91 "a" 1 = true ∧ art2_62_c_geldt true 98 "c" 2 = true ∧ art2_62_c_geldt true 96 "" 1 = true ∧
    art2_62_c_geldt true 98 "" 6 = true ∧ art2_62_c_geldt true 79 "" 1 = true ∧ art2_62_c_geldt false 79 "" 1 = false := by decide

/-! ## Beschermde woorden (art. 2:63) -/

/-- Art. 2:63 lid 1: verboden gebruik van een beschermd woord bij het doen van zaken. -/
@[artikel "2:63" 1]
def art2_63_verboden (r : Rechtsvorm) (gebruikt : Ledennaam) (doetZaken : Bool) : Bool :=
  !([Rechtsvorm.cooperatie, .onderlingeWaarborgmaatschappij].contains r) && doetZaken && (gebruikt.cooperatief || gebruikt.onderling || gebruikt.wederkerig)

/-- Art. 2:63 lid 2: deze rechtspersoon kan een verbod met dwangsom vorderen. -/
@[artikel "2:63" 2]
def art2_63_lid2_kanVorderen (eiser overtreder : Rechtsvorm) (gebruikt : Ledennaam) (doetZaken : Bool) : Bool :=
  [Rechtsvorm.cooperatie, .onderlingeWaarborgmaatschappij].contains eiser && art2_63_verboden overtreder gebruikt doetZaken

/-- **Een bv mag zich niet coöperatief noemen, en elke coöperatie kan daartegen optreden**, ook als zij geen concurrent is. Een onderlinge mag het woord volgens dit artikel wel
gebruiken. Een vereniging die geen zaken doet, overtreedt niets. -/
theorem art2_63_woorden : art2_63_lid2_kanVorderen .cooperatie .beslotenVennootschap { cooperatief := true } true = true ∧
    art2_63_lid2_kanVorderen .beslotenVennootschap .beslotenVennootschap { cooperatief := true } true = false ∧
    art2_63_verboden .onderlingeWaarborgmaatschappij { cooperatief := true } true = false ∧ art2_63_verboden .vereniging { onderling := true } false = false ∧
    art2_63_verboden .vereniging { wederkerig := true } true = true ∧ art2_63_verboden .vereniging { onderling := true } true = true ∧ art2_63_verboden .stichting {} true = false := by decide

/-! ## Grenzen -/

/-- **Verenigingsregels gelden niet voor een bv, en een stichting kan geen coöperatienaam hebben die klopt.** -/
theorem art2_53a_en_54_andereVormen (t : Bool) (b : Verenigingsbepaling) (n : Ledennaam) (r : Bijdrageregeling) : b.geldt t .beslotenVennootschap = false ∧ n.voldoet .stichting r = false := by
  cases b <;> simp [Verenigingsbepaling.geldt, Ledennaam.voldoet]

/-- **Zwijgen de statuten over de maatstaf, dan telt ieder voor één**, ook naast een lid dat veel meer leverde. Alle overige gegevens zijn nodig, niet slechts een ervan. -/
theorem art2_55_en_58_alles : art2_55_omslag 900 false [{ maatstaf := 5 }, { maatstaf := 1 }] = [450, 450] ∧
    Ledenjaarstukken.voldoen { ondertekendDoorAllen := true, overigeGegevens := [.accountantsverklaring] } .groot = false := by decide

/-- **De bewaarplicht begint op de dag van de aanvraag, en de herhaling per deurwaarder kan als de erkenning op dag vijftien komt.** -/
theorem art2_61_eersteDag : let d := Datum.nr ⟨2026, 9, 1⟩
    art2_61_b_bewaren d false d = true ∧ Ledenopzegging.afzonderlijkGeschrift.gevolg d (some (d + 15)) (d + 16) = (true, true) := by decide +kernel

/-- **Niemand draagt meer polissen over dan hij heeft.** -/
theorem art2_62_nietMeer (o n : Verzekerde) (k : Nat) : (o.draagtOver n k).1.lopend + (o.draagtOver n k).2.lopend = o.lopend + n.lopend := by
  simp only [Verzekerde.draagtOver]; omega

/-- **Van art. 2:79 tot en met 2:92 vallen alleen 2:89a, 2:92a en 2:92b buiten de verwijzing.** -/
theorem art2_62_c_reeks : ([79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92].all fun n => art2_62_c_geldt true n "" 1) = true ∧ art2_62_c_geldt true 89 "a" 1 = false ∧
    art2_62_c_geldt true 92 "a" 1 = false ∧ art2_62_c_geldt true 92 "b" 1 = false ∧ art2_62_c_geldt true 93 "" 1 = false ∧ art2_62_c_geldt true 98 "c" 1 = true := by decide

end Wetgeving.BurgerlijkWetboek
