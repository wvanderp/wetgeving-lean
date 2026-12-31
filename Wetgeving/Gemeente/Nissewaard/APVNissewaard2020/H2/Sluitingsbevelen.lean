import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H1.Algemeen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Aanwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.OpenbareInrichtingen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H3.Begrippen
import Wetgeving.Rijk.Alcoholwet.H01.Vergunning
import Wetgeving.Rijk.Dienstenwet.H05.Fictie
import Wetgeving.Rijk.Gemeentewet.H11.Burgemeester
import Wetgeving.Rijk.Handelsregisterwet2007.H02.Inschrijving
import Wetgeving.Gemeente.Nissewaard.OmgevingsplanNissewaard.H22.Plan

/-!
# Hoofdstuk 2, afdeling 6A — Sluiting en ondernemersklimaat (2:38 en 2:38a)

* 2:38: de burgemeester sluit een publiek gebouw, erf, perceel of andere ruimte;
* 2:38a: een vergunningplicht voor aangewezen gebouwen, gebieden of bedrijfsmatige activiteiten.

Voor 2:38a lid 2 is geen aanwijzing van Nissewaard gevonden. De besluiten zijn invoer; zonder besluit geldt
de vergunningplicht nergens (`art2_38a_zonderBesluit`).
-/

namespace Wetgeving.APVNissewaard2020.H2

open Wetgeving
open H5 (Aanwijzingsbesluit Locatie)

/-! ## 2:38 Sluiting van voor het publiek toegankelijke gebouwen -/

/-- Wat de burgemeester wil sluiten. -/
@[artikel "2:38"]
inductive Art2_38_Object where
  /-- Een voor het publiek openstaand gebouw of het erf daarvan (art. 174 lid 1 Gemeentewet). `seks`: de
  activiteit die er plaatsvindt, met de drie ruimtekenmerken van een seksinrichting (3:2). -/
  | gebouwOfErf (o : Gemeentewet.Art174_Object)
      (seks : Option (H3.Activiteit × (Bool × Bool × Bool)) := none)
  /-- Een perceel, een deel daarvan of een andere ruimte. `woningInGebruik`: een woning die als zodanig in
  gebruik is. -/
  | perceelOfRuimte (woningInGebruik : Bool)
  deriving DecidableEq, Repr

/-- APV 2:38 lid 1: dit object kan worden gesloten. Of iets een seksinrichting is, volgt uit 3:2. -/
def Art2_38_Object.sluitbaar : Art2_38_Object → Bool
  | .gebouwOfErf o seks => Gemeentewet.art174_lid1_publiekGebouwOfErf o &&
      !seks.any fun (a, publiek, besloten, onderdeel) =>
        H3.art3_2_seksinrichting a publiek besloten onderdeel
  | .perceelOfRuimte woning => !woning

/-- De belangen van 2:38 lid 1. -/
@[artikel "2:38"]
inductive Art2_38_Belang where
  | openbareOrde | overlast | woonOfLeefklimaat
  deriving DecidableEq, Repr

/-- APV 2:38 lid 1: de burgemeester kan de sluiting bevelen. `vereistVoor`: de belangen waarvoor de sluiting
naar zijn oordeel vereist is. -/
@[artikel "2:38" 1]
def art2_38_lid1_kanSluiten (o : Art2_38_Object) (vereistVoor : List Art2_38_Belang) : Bool :=
  o.sluitbaar && !vereistVoor.isEmpty

/-- Een café kan worden gesloten, een seksinrichting niet (daarvoor geldt hoofdstuk 3), een bewoonde woning
niet, een leegstaande wel. -/
example :
    let g : Gemeentewet.Art174_Object := { voorPubliekOpenstaandGebouw := true }
    art2_38_lid1_kanSluiten (.gebouwOfErf g) [.openbareOrde] = true ∧
    art2_38_lid1_kanSluiten (.gebouwOfErf g (some (H3.voorbeeldVertoning, true, true, true)))
      [.openbareOrde] = false ∧
    art2_38_lid1_kanSluiten (.gebouwOfErf {}) [.openbareOrde] = false ∧
    art2_38_lid1_kanSluiten (.perceelOfRuimte true) [.overlast] = false ∧
    art2_38_lid1_kanSluiten (.perceelOfRuimte false) [.overlast] = true ∧
    art2_38_lid1_kanSluiten (.perceelOfRuimte false) [] = false := by
  decide

/-- **Bevinding.** Het opschrift noemt "voor publiek toegankelijke gebouwen", maar lid 1 geldt ook voor een
ruimte die niet voor publiek openstaat, zoals een loods. Voor die lokalen heeft art. 174a Gemeentewet een
eigen, zwaardere sluitingsgrond: overlast alleen is daar niet genoeg. -/
theorem art2_38_ruimerDan174a :
    art2_38_lid1_kanSluiten (.perceelOfRuimte false) [.overlast] = true ∧
    Gemeentewet.art174a_lid1_grond .gedragingen .ernstigeVreesVoorVerstoring = false := by
  decide

/-- Een sluiting van 2:38. -/
@[artikel "2:38"]
structure Art2_38_Sluiting where
  /-- Lid 2: wanneer het afschrift bij de toegang is aangebracht. -/
  aangebracht : Option Moment
  /-- Het einde van een sluiting voor bepaalde duur; `none`: onbepaalde duur. -/
  einde : Option Moment := none
  /-- Lid 6: wanneer de burgemeester de sluiting heeft opgeheven. -/
  opgeheven : Option Moment := none

/-- APV 2:38 lid 2: de sluiting is van kracht vanaf het aanbrengen van het afschrift, tot het einde of de
opheffing. -/
def Art2_38_Sluiting.vanKracht (s : Art2_38_Sluiting) (t : Moment) : Bool :=
  s.aangebracht.any (fun a => decide (a.tijdstip ≤ t.tijdstip)) &&
    s.einde.all (fun e => decide (t.tijdstip < e.tijdstip)) &&
    s.opgeheven.all fun o => decide (t.tijdstip < o.tijdstip)

/-- Wat iemand bij een sluiting doet. -/
@[artikel "2:38"]
inductive Art2_38_Gedraging where
  /-- Lid 3: verhinderen dat het afschrift wordt aangebracht. -/
  | aanbrengenVerhinderen
  /-- Lid 3: het afschrift weghalen of laten weghalen. -/
  | afschriftWeghalen
  /-- Lid 4: bezoekers toelaten of laten verblijven. `rechthebbendeOfBeheerder`: de hoedanigheid van wie dat
  doet. -/
  | bezoekersToelaten (rechthebbendeOfBeheerder : Bool)
  deriving DecidableEq, Repr

/-- APV 2:38 leden 3–4: de gedraging is op `t` een overtreding. -/
@[artikel "2:38"]
def art2_38_overtreding (s : Art2_38_Sluiting) (g : Art2_38_Gedraging) (t : Moment) : Bool :=
  match g with
  | .aanbrengenVerhinderen => true
  | .afschriftWeghalen => s.vanKracht t
  | .bezoekersToelaten r => r && s.vanKracht t

/-- Het bord hangt vanaf 9 februari 2024 12.00 uur, voor een maand. Een kwartier eerder mag de eigenaar nog
bezoekers toelaten, daarna niet, na afloop weer wel. -/
example :
    let s : Art2_38_Sluiting :=
      { aangebracht := some (.op voorbeelddag 12 0), einde := some (.op ⟨2024, 3, 9⟩ 12 0) }
    art2_38_overtreding s (.bezoekersToelaten true) (.op voorbeelddag 11 45) = false ∧
    art2_38_overtreding s (.bezoekersToelaten true) (.op voorbeelddag 12 0) = true ∧
    art2_38_overtreding s (.bezoekersToelaten false) (.op voorbeelddag 12 0) = false ∧
    art2_38_overtreding s (.bezoekersToelaten true) (.op ⟨2024, 3, 9⟩ 12 0) = false := by
  decide +kernel

/-- APV 2:38 lid 6: opheffing op aanvraag van een belanghebbende. Er zijn altijd voldoende garanties nodig
(oordeel). Bij een sluiting voor bepaalde duur moeten er ook later bekend geworden feiten zijn. -/
@[artikel "2:38" 6]
def art2_38_lid6_kanOpheffen (s : Art2_38_Sluiting) (aanvraagBelanghebbende voldoendeGaranties
    nieuweFeitenGevenAanleiding : Bool) : Bool :=
  aanvraagBelanghebbende && voldoendeGaranties && (s.einde.isNone || nieuweFeitenGevenAanleiding)

theorem art2_38_lid6_nietNaEinde :
    let s : Art2_38_Sluiting := { aangebracht := some (.op voorbeelddag 12 0) }
    art2_38_lid6_kanOpheffen s true true false = true ∧
    art2_38_lid6_kanOpheffen { s with einde := some (.op ⟨2024, 3, 9⟩ 12 0) } true true false = false := by
  decide

/-! APV 2:38 lid 5 verplicht de burgemeester "een vergunning als bedoeld in het derde lid" te weigeren bij
strijd met het omgevingsplan. Lid 3 van 2:38 kent geen vergunning; het lid heeft hier dus geen werking. De
tekst is gelijk aan die van 2:38a lid 5, waar lid 3 wel een vergunning kent (`art2_38a_lid5_moetWeigeren`). -/

/-! ## 2:38a Tegengaan onveilig, niet leefbaar en malafide ondernemersklimaat -/

/-- Een soort bedrijfsmatige activiteit, zoals de burgemeester die in een aanwijzing benoemt. -/
abbrev Bedrijfsactiviteit := String

/-- Een bedrijfsmatige activiteit, met de feiten die lid 1 onder c nodig heeft. De uitgezonderde bedrijven
worden door de artikelen en wetten zelf herkend. -/
@[artikel "2:38a"]
structure Art2_38a_Activiteit where
  activiteit : Bedrijfsactiviteit
  locatie : Locatie
  bedrijfsmatig : Bool := true
  /-- Zij vindt plaats in een voor het publiek toegankelijk gebouw of op een perceel daarbij. -/
  gebouw : Gemeentewet.Art174_Object := { voorPubliekOpenstaandGebouw := true }
  /-- De activiteit volgens de begrippen van hoofdstuk 3, met de kenmerken van een seksinrichting. -/
  seks : Option (H3.Activiteit × (Bool × Bool × Bool)) := none
  /-- De verstrekking van alcoholhoudende drank, voor de Alcoholwet. -/
  alcoholPlaats : Option Alcoholwet.Art1_Lid3_Plaats := none
  verstrekkingen : List Alcoholwet.Verstrekking := []
  /-- De ruimte als openbare inrichting (2:27), met de feiten van 2:28 leden 2–3. -/
  inrichting : Option (Art2_27_Ruimte × Art2_28_Locatie) := none
  vrijstelling2_28 : Option Art2_28_Lid3_Besluit := none
  /-- Een coffeeshop. De APV omschrijft dat begrip niet (een feit). -/
  coffeeshop : Bool := false
  woningInGebruik : Bool := false

/-- Een seksinrichting of escortbedrijf waarvoor de APV een vergunning eist. 3:3 lid 1 eist die voor elk
seksbedrijf, en beide zijn dat (`art3_2_escort_is_prostitutiebedrijf`,
`art3_2_prostitutiebedrijf_is_seksbedrijf`). -/
def Art2_38a_Activiteit.seksbedrijf (a : Art2_38a_Activiteit) : Bool :=
  a.seks.any fun (s, publiek, besloten, onderdeel) =>
    H3.art3_2_seksinrichting s publiek besloten onderdeel || decide (H3.art3_2_escortbedrijf s)

/-- Een horecabedrijf waarvoor art. 3 Alcoholwet of APV 2:28 een vergunning eist. -/
def Art2_38a_Activiteit.vergunningplichtigeHoreca (a : Art2_38a_Activiteit) : Bool :=
  (a.alcoholPlaats.any (Alcoholwet.art3_vergunningplichtig · a.verstrekkingen) &&
      Alcoholwet.art1_horecabedrijf a.verstrekkingen) ||
    a.inrichting.any fun (r, l) => decide (art2_28_lid1_verboden r l a.vrijstelling2_28 false)

/-- APV 2:38a lid 1 onder c: een bedrijf in de zin van dit artikel. -/
@[artikel "2:38a" 1]
def art2_38a_lid1c_bedrijf (a : Art2_38a_Activiteit) : Bool :=
  a.bedrijfsmatig && Gemeentewet.art174_lid1_publiekGebouwOfErf a.gebouw && !a.seksbedrijf &&
    !a.vergunningplichtigeHoreca && !a.coffeeshop && !a.woningInGebruik

/-- Een kapper is een bedrijf in de zin van 2:38a. Een café niet: 2:28 eist daar al een vergunning. Een
koffiehoek als nevenactiviteit in een winkel is van 2:28 vrijgesteld en valt er dus wel onder. -/
example :
    let k : Art2_38a_Activiteit := { activiteit := "kapper", locatie := "Raadhuislaan" }
    art2_38a_lid1c_bedrijf k = true ∧
    art2_38a_lid1c_bedrijf { k with inrichting := some (art2_27_voorbeeldCafe, .elders) } = false ∧
    art2_38a_lid1c_bedrijf
      { k with inrichting := some (art2_27_voorbeeldCafe, .winkel ⟨true, true, true⟩ true) } = true ∧
    art2_38a_lid1c_bedrijf { k with seks := some (H3.voorbeeldVertoning, true, true, true) } = false ∧
    art2_38a_lid1c_bedrijf { k with woningInGebruik := true } = false := by
  decide

/-- APV 2:38a lid 1 onder a: de exploitant is de natuurlijke persoon, bestuurder of vertegenwoordiger voor
wiens rekening en risico de activiteiten worden uitgeoefend. Onder b: de exploitant en wie leiding geeft. -/
@[artikel "2:38a" 1]
structure Art2_38a_Betrokkene where
  naam : String
  voorRekeningEnRisico : Bool := false
  geeftLeiding : Bool := false
  /-- In enig opzicht van slecht levensgedrag (oordeel van de burgemeester). -/
  slechtLevensgedrag : Bool := false
  deriving DecidableEq, Repr

@[artikel "2:38a" 1]
def art2_38a_lid1a_exploitant (b : Art2_38a_Betrokkene) : Bool := b.voorRekeningEnRisico

/-- APV 2:38a lid 1 onder b. **Bevinding.** Het artikel gebruikt "leidinggevende" verder niet; de leden 4, 6,
8, 12 en 13 noemen een "beheerder", die lid 1 niet omschrijft. **Interpretatie:** dat is de
leidinggevende. -/
@[artikel "2:38a" 1]
def art2_38a_lid1b_leidinggevende (b : Art2_38a_Betrokkene) : Bool :=
  art2_38a_lid1a_exploitant b || b.geeftLeiding

/-- Wat een aanwijzing van lid 2 aanwijst. -/
@[artikel "2:38a"]
inductive Art2_38a_Bereik where
  /-- Een gebouw of gebied; `activiteiten`: de activiteiten waartoe de aanwijzing zich beperkt, `none`:
  geen beperking. -/
  | gebouwOfGebied (activiteiten : Option (List Bedrijfsactiviteit))
  /-- Een bedrijfsmatige activiteit in de hele gemeente. -/
  | heleGemeente (activiteit : Bedrijfsactiviteit)
  deriving DecidableEq, Repr

/-- Een aanwijzing van APV 2:38a lid 2. -/
@[artikel "2:38a"]
structure Art2_38a_Aanwijzing where
  besluit : Aanwijzingsbesluit
  bereik : Art2_38a_Bereik
  /-- De leefbaarheid of de openbare orde en veiligheid staat onder druk (oordeel). -/
  onderDruk : Bool
  /-- Er bestaat ernstige vrees dat dit gebeurt (oordeel). -/
  ernstigeVrees : Bool := false
  deriving DecidableEq, Repr

/-- APV 2:38a lid 2: de aanwijzing mocht worden gegeven. Ernstige vrees is alleen genoeg voor een gebouw of
gebied, niet voor een activiteit in de hele gemeente. -/
@[artikel "2:38a" 2]
def art2_38a_lid2_kanAanwijzen (a : Art2_38a_Aanwijzing) : Bool :=
  a.besluit.orgaan == .burgemeester &&
    match a.bereik with
    | .gebouwOfGebied _ => a.onderDruk || a.ernstigeVrees
    | .heleGemeente _ => a.onderDruk

/-- De aanwijzing treft deze activiteit op dag `d`. Lid 3 onder a spreekt van "door de burgemeester benoemde
bedrijfsmatige activiteiten", terwijl lid 2 een beperking tot activiteiten facultatief maakt. We lezen een
aanwijzing zonder beperking als: alle activiteiten. -/
def Art2_38a_Aanwijzing.treft (b : Art2_38a_Aanwijzing) (a : Art2_38a_Activiteit) (d : Dag) : Bool :=
  art2_38a_lid2_kanAanwijzen b &&
    match b.bereik with
    | .gebouwOfGebied acts =>
      aangewezenDoor .burgemeester [b.besluit] a.locatie d && acts.all (·.contains a.activiteit)
    | .heleGemeente act => b.besluit.looptijd.geldtOp (Kalender.datumVan d) && act == a.activiteit

/-- APV 2:38a lid 3: een bedrijf uitoefenen of wijzigen zonder vergunning, waar een aanwijzing geldt. Er is
geen aanwijzing gevonden; `besluiten` is invoer. -/
@[artikel "2:38a" 3]
def art2_38a_lid3_verboden (besluiten : List Art2_38a_Aanwijzing) (a : Art2_38a_Activiteit)
    (vergunning : Bool) (d : Dag) : Bool :=
  art2_38a_lid1c_bedrijf a && besluiten.any (·.treft a d) && !vergunning

/-- Zonder aanwijzing van de burgemeester is er geen vergunningplicht. -/
theorem art2_38a_zonderBesluit (a : Art2_38a_Activiteit) (v : Bool) (d : Dag) :
    art2_38a_lid3_verboden [] a v d = false := by
  simp [art2_38a_lid3_verboden]

/-- Een (verzonnen) aanwijzing van een straat voor kappers raakt een kapper daar, geen bakker en geen kapper
elders. Een aanwijzing voor de hele gemeente kan niet op ernstige vrees alleen steunen. -/
example :
    let k : Art2_38a_Activiteit := { activiteit := "kapper", locatie := "Raadhuislaan" }
    let b : Art2_38a_Aanwijzing :=
      { besluit := voorbeeldAanwijzing, bereik := .gebouwOfGebied (some ["kapper"]), onderDruk := false,
        ernstigeVrees := true }
    let d := voorbeelddag.nr
    art2_38a_lid3_verboden [b] k false d = true ∧
    art2_38a_lid3_verboden [b] k true d = false ∧
    art2_38a_lid3_verboden [b] { k with activiteit := "bakker" } false d = false ∧
    art2_38a_lid3_verboden [b] { k with locatie := "Elders" } false d = false ∧
    art2_38a_lid3_verboden [{ b with bereik := .heleGemeente "kapper" }] k false d = false ∧
    art2_38a_lid3_verboden [{ b with bereik := .heleGemeente "kapper", onderDruk := true }]
      { k with locatie := "Elders" } false d = true := by
  decide +kernel

/-- APV 2:38a lid 4: gronden naast 1:8. Onder a, b en d zijn het oordelen van de burgemeester. -/
@[artikel "2:38a" 4]
structure Art2_38a_Weigeringsoordeel where
  /-- a: in het belang van het voorkomen of beperken van overlast of strafbare feiten. -/
  overlastOfStrafbareFeiten : Bool := false
  /-- b: de leefbaarheid in het gebied wordt nadelig beïnvloed of dat dreigt. -/
  leefbaarheidNadeligOfDreiging : Bool := false
  /-- b: dat komt door de wijze van exploitatie. -/
  doorWijzeVanExploitatie : Bool := false
  /-- d: naar redelijke verwachting wijkt de feitelijke toestand af van de aanvraag. -/
  verwachteAfwijking : Bool := false
  deriving DecidableEq, Repr

/-- APV 2:38a lid 4, met 1:8 ("onverminderd"): de burgemeester kan de vergunning weigeren. -/
@[artikel "2:38a" 4]
def art2_38a_lid4_kanWeigeren (aanvraag : Aanvraag) (o : H1.Art1_8_Oordeel)
    (w : Art2_38a_Weigeringsoordeel) (betrokkenen : List Art2_38a_Betrokkene) : Prop :=
  H1.Art1_8_Grond aanvraag o ∨ w.overlastOfStrafbareFeiten = true ∨
    (w.leefbaarheidNadeligOfDreiging = true ∧ w.doorWijzeVanExploitatie = true) ∨
    betrokkenen.any (fun b => art2_38a_lid1b_leidinggevende b && b.slechtLevensgedrag) = true ∨
    w.verwachteAfwijking = true

/-- Lid 4 onder b vraagt een oorzaak: gaat de leefbaarheid achteruit door iets anders dan de wijze van
exploitatie, zoals het soort winkel, dan is dat geen grond om te weigeren. -/
theorem art2_38a_lid4b_andereOorzaak (a : Aanvraag) (o : H1.Art1_8_Oordeel) (w : Art2_38a_Weigeringsoordeel)
    (bs : List Art2_38a_Betrokkene) (h : w.doorWijzeVanExploitatie = false) :
    art2_38a_lid4_kanWeigeren a o { w with leefbaarheidNadeligOfDreiging := true } bs ↔
      art2_38a_lid4_kanWeigeren a o { w with leefbaarheidNadeligOfDreiging := false } bs := by
  simp [art2_38a_lid4_kanWeigeren, h]

/-- APV 2:38a lid 5: de burgemeester moet weigeren als de vestiging of de exploitatie op die plaats in strijd
is met het omgevingsplan. Het plan per perceel (`d`) is wat het Omgevingsloket daar toont. -/
@[artikel "2:38a" 5]
def art2_38a_lid5_moetWeigeren {L : Type} (d : OmgevingsplanNissewaard.LokaalDeel L) (op : Datum)
    (plaats : L) (a : OmgevingsplanNissewaard.Activiteit) : Bool :=
  OmgevingsplanNissewaard.strijdMetOmgevingsplan d op.nr plaats { a with gebruik := .bedrijf }

/-- Het plan beslist: op perceel 1 laat een (verzonnen) bestemmingsplan geen bedrijf toe, op perceel 2
wel. -/
theorem art2_38a_lid5_planBeslist :
    let d : OmgevingsplanNissewaard.LokaalDeel Nat := { besluiten := [
      { figuur := .bestemmingsplan, inwerkingtreding := 0
        regels := [{ bron := "voorbeeld", geldtOp := (· == 1)
                     werking := .functie fun a => a.gebruik == .ander }] }] }
    let a : OmgevingsplanNissewaard.Activiteit := { gebruik := .bedrijf, feiten := { plaats := .bouwwerk } }
    art2_38a_lid5_moetWeigeren d voorbeelddag 1 a = true ∧
    art2_38a_lid5_moetWeigeren d voorbeelddag 2 a = false := by
  decide +kernel

/-- De aanvraag van APV 2:38a leden 6 en 7. -/
@[artikel "2:38a"]
structure Art2_38a_Aanvraag where
  aanvrager : Art2_38a_Betrokkene
  vastgesteldFormulier : Bool := true
  activiteiten : List Bedrijfsactiviteit
  /-- a: voor iedere exploitant en beheerder: de naam, en of persoonsgegevens en burgerservicenummer zijn
  verstrekt. -/
  personen : List (String × Bool)
  /-- b. -/
  adres : Option String
  handelsregisternummer : Option Nat
  datum : Datum
  /-- Lid 7: de burgemeester vroeg aanvullende gegevens; of die er zijn. -/
  aanvullend : Option Bool := none
  deriving DecidableEq, Repr

/-- APV 2:38a leden 6 en 7: de aanvraag voldoet. Het handelsregister bevestigt het nummer: het hoort bij een
onderneming met een vestiging op het opgegeven adres. `betrokkenen`: alle exploitanten en beheerders. -/
@[artikel "2:38a" 6]
def art2_38a_lid6_volledig (register : List (Handelsregisterwet2007.Inschrijving String))
    (betrokkenen : List Art2_38a_Betrokkene) (a : Art2_38a_Aanvraag) : Bool :=
  art2_38a_lid1a_exploitant a.aanvrager && a.vastgesteldFormulier && !a.activiteiten.isEmpty &&
    (betrokkenen.filter art2_38a_lid1b_leidinggevende).all (fun b => a.personen.contains (b.naam, true)) &&
    (match a.adres, a.handelsregisternummer with
      | some adres, some nummer =>
        Handelsregisterwet2007.nummerVanVestigingOp register nummer adres a.datum.nr
      | _, _ => false) &&
    a.aanvullend.getD true

/-- Met het nummer uit het handelsregister is de aanvraag volledig; met een nummer van een ander adres, of
zonder de gegevens van een beheerder, niet. -/
example :
    let r := Handelsregisterwet2007.voorbeeldRegister
    let e : Art2_38a_Betrokkene := { naam := "A", voorRekeningEnRisico := true }
    let b : Art2_38a_Betrokkene := { naam := "B", geeftLeiding := true }
    let a : Art2_38a_Aanvraag :=
      { aanvrager := e, activiteiten := ["kapper"], personen := [("A", true)], adres := some "Markt 1",
        handelsregisternummer := some 11, datum := voorbeelddag }
    art2_38a_lid6_volledig r [e] a = true ∧
    art2_38a_lid6_volledig r [e] { a with adres := some "Markt 2" } = false ∧
    art2_38a_lid6_volledig r [e] { a with handelsregisternummer := some 99 } = false ∧
    art2_38a_lid6_volledig r [e, b] a = false ∧
    art2_38a_lid6_volledig r [e] { a with aanvullend := some false } = false := by
  decide +kernel

/-- De vergunning van 2:38a. -/
@[artikel "2:38a"]
structure Art2_38a_Vergunning where
  activiteiten : List Bedrijfsactiviteit
  /-- Lid 12: de vermelde beheerders. -/
  beheerders : List String
  verleend : Dag
  /-- Lid 11 onder b: de dag waarop de vergunning onherroepelijk werd. -/
  onherroepelijk : Option Dag := none
  deriving DecidableEq, Repr

/-- APV 2:38a lid 12: geopend voor bezoekers zonder dat een vermelde beheerder aanwezig is. -/
@[artikel "2:38a" 12]
def art2_38a_lid12_verboden (v : Option Art2_38a_Vergunning) (geopend : Bool) (aanwezigen : List String) :
    Bool :=
  geopend && !aanwezigen.any fun n => v.any (·.beheerders.contains n)

/-- APV 2:38a lid 13: exploitant en beheerder zien erop toe dat er geen strafbare feiten plaatsvinden. Wie
toezicht houdt, voldoet, ook als er toch een feit plaatsvindt. -/
@[artikel "2:38a" 13]
def art2_38a_lid13_nageleefd (b : Art2_38a_Betrokkene) (houdtToezicht : Bool) : Bool :=
  !art2_38a_lid1b_leidinggevende b || houdtToezicht

/-- **Bevinding.** Lid 12 beperkt zich niet tot bedrijven met een vergunningplicht. "Een bedrijf" is volgens
lid 1 onder c elk bedrijf in een publiek gebouw. Letterlijk mag een kapper buiten een aangewezen gebied dus
nooit open zijn, want er is geen vergunning waarop een beheerder staat. -/
theorem art2_38a_lid12_letterlijk (aanwezigen : List String) :
    art2_38a_lid12_verboden none true aanwezigen = true := by
  simp [art2_38a_lid12_verboden]

/-- De situatie van een vergund of vergunningplichtig bedrijf, voor de leden 8 en 9. -/
@[artikel "2:38a"]
structure Art2_38a_Situatie where
  activiteit : Art2_38a_Activiteit
  vergunning : Option Art2_38a_Vergunning
  /-- Alle personen, met of zij toezicht houden (lid 13). -/
  betrokkenen : List (Art2_38a_Betrokkene × Bool)
  geopend : Bool := true
  aanwezigen : List String
  /-- a: het bedrijf tast de openbare orde aan of dreigt dat te doen (oordeel). -/
  ordeAangetastOfDreiging : Bool := false
  /-- b (oordeel): het bedrijf beïnvloedt de leefbaarheid in het gebied nadelig of dreigt dat te doen. -/
  leefbaarheidNadeligOfDreiging : Bool := false
  /-- b (oordeel): dat komt door de wijze van exploitatie. -/
  doorWijzeVanExploitatie : Bool := false
  /-- e: een exploitant of beheerder is betrokken bij, ernstig nalatig bij of gedoogt strafbare feiten of
  activiteiten die de openbare orde nadelig beïnvloeden. -/
  betrokkenNalatigOfGedogend : Bool := false
  /-- f: er zijn strafbare feiten in het bedrijf (feit). -/
  strafbareFeiten : Bool := false
  /-- g: naar redelijke verwachting wijkt de feitelijke toestand af van de vergunning. -/
  afwijkingVanVergunning : Bool := false

/-- De activiteit past binnen de verleende vergunning. -/
def Art2_38a_Situatie.vergund (s : Art2_38a_Situatie) : Bool :=
  s.vergunning.any (·.activiteiten.contains s.activiteit.activiteit)

/-- APV 2:38a lid 8 onder c: gehandeld in strijd met dit artikel: lid 3, 12 of 13. Lid 10 komt pas na een
sluiting aan bod. -/
@[artikel "2:38a" 8]
def art2_38a_lid8c_strijd (besluiten : List Art2_38a_Aanwijzing) (s : Art2_38a_Situatie) (d : Dag) : Bool :=
  art2_38a_lid3_verboden besluiten s.activiteit s.vergund d ||
    art2_38a_lid12_verboden s.vergunning s.geopend s.aanwezigen ||
    s.betrokkenen.any fun (b, toezicht) => !art2_38a_lid13_nageleefd b toezicht

/-- APV 2:38a lid 8 onder a–g: de gronden om in te trekken of te wijzigen, naast die van 1:6. -/
@[artikel "2:38a" 8]
def art2_38a_lid8_grond (besluiten : List Art2_38a_Aanwijzing) (s : Art2_38a_Situatie) (d : Dag) : Bool :=
  s.ordeAangetastOfDreiging || (s.leefbaarheidNadeligOfDreiging && s.doorWijzeVanExploitatie) ||
    art2_38a_lid8c_strijd besluiten s d ||
    s.betrokkenen.any (fun (b, _) => art2_38a_lid1b_leidinggevende b && b.slechtLevensgedrag) ||
    s.betrokkenNalatigOfGedogend || s.strafbareFeiten || s.afwijkingVanVergunning

/-- APV 2:38a lid 8 met 1:6 ("onverminderd"): de burgemeester kan de vergunning intrekken of wijzigen. -/
@[artikel "2:38a" 8]
def art2_38a_lid8_kanIntrekken {P B : Type} (v : H1.Vergunning P B) (f : H1.Art1_6_Feiten B)
    (besluiten : List Art2_38a_Aanwijzing) (s : Art2_38a_Situatie) (d : Dag) : Prop :=
  s.vergunning.isSome = true ∧ (H1.art1_6_intrekbaar v f d ∨ art2_38a_lid8_grond besluiten s d = true)

/-- APV 2:38a lid 9: de burgemeester kan het bedrijf sluiten bij strijd met lid 3 of in een situatie van
lid 8. -/
@[artikel "2:38a" 9]
def art2_38a_lid9_kanSluiten (besluiten : List Art2_38a_Aanwijzing) (s : Art2_38a_Situatie) (d : Dag) :
    Bool :=
  art2_38a_lid1c_bedrijf s.activiteit &&
    (art2_38a_lid3_verboden besluiten s.activiteit s.vergund d || art2_38a_lid8_grond besluiten s d)

/-- **Bevinding.** De letterlijke lezing van lid 12 werkt door in lid 8 onder c en lid 9. Een kapper zonder
vergunning die open is, kan dan worden gesloten, ook als de burgemeester niets heeft aangewezen en er geen
vergunningplicht is. -/
theorem art2_38a_lid9_zonderAanwijzing (s : Art2_38a_Situatie) (d : Dag)
    (hb : art2_38a_lid1c_bedrijf s.activiteit = true) (hv : s.vergunning = none)
    (ho : s.geopend = true) :
    art2_38a_lid3_verboden [] s.activiteit s.vergund d = false ∧
      art2_38a_lid9_kanSluiten [] s d = true := by
  refine ⟨art2_38a_zonderBesluit _ _ _, ?_⟩
  simp [art2_38a_lid9_kanSluiten, art2_38a_lid8_grond, art2_38a_lid8c_strijd, art2_38a_lid12_verboden,
    hb, hv, ho]

/-- Ook voor intrekken en sluiten telt alleen schade aan de leefbaarheid door de wijze van exploitatie. -/
theorem art2_38a_lid9_andereOorzaak (bs : List Art2_38a_Aanwijzing) (s : Art2_38a_Situatie) (d : Dag)
    (h : s.doorWijzeVanExploitatie = false) :
    art2_38a_lid9_kanSluiten bs { s with leefbaarheidNadeligOfDreiging := true } d =
      art2_38a_lid9_kanSluiten bs { s with leefbaarheidNadeligOfDreiging := false } d := by
  simp [art2_38a_lid9_kanSluiten, art2_38a_lid8_grond, art2_38a_lid8c_strijd, Art2_38a_Situatie.vergund, h]

/-- Komt de schade aan de leefbaarheid wel door de wijze van exploitatie, dan kan de burgemeester zowel de vergunning
intrekken als het bedrijf sluiten. Intrekken kan alleen als er een vergunning is, sluiten ook zonder. -/
theorem art2_38a_lid8_intrekkenOfSluiten {P B : Type} (v : H1.Vergunning P B) (f : H1.Art1_6_Feiten B)
    (bs : List Art2_38a_Aanwijzing) (s : Art2_38a_Situatie) (d : Dag)
    (hb : art2_38a_lid1c_bedrijf s.activiteit = true) (hl : s.leefbaarheidNadeligOfDreiging = true)
    (hw : s.doorWijzeVanExploitatie = true) :
    (art2_38a_lid8_kanIntrekken v f bs s d ↔ s.vergunning.isSome = true) ∧
      art2_38a_lid9_kanSluiten bs s d = true := by
  simp [art2_38a_lid8_kanIntrekken, art2_38a_lid9_kanSluiten, art2_38a_lid8_grond, hb, hl, hw]

/-- APV 2:38a lid 10: een krachtens lid 9 gesloten bedrijf betreden of er verblijven zonder schriftelijke
toestemming van de burgemeester. `sluiting`: de situatie waarin en de dag waarop de burgemeester het bedrijf
sloot, als dat is gebeurd; lid 9 beslist of dat kon. -/
@[artikel "2:38a" 10]
def art2_38a_lid10_verboden (besluiten : List Art2_38a_Aanwijzing)
    (sluiting : Option (Art2_38a_Situatie × Dag)) (d : Dag)
    (betreedtOfVerblijft schriftelijkeToestemming : Bool) : Bool :=
  sluiting.any (fun (s, van) => art2_38a_lid9_kanSluiten besluiten s van && decide (van ≤ d)) &&
    betreedtOfVerblijft && !schriftelijkeToestemming

/-- Een vergunde kapper met een vermelde beheerder geeft geen grond. Zonder die beheerder, bij slecht
levensgedrag of zonder vergunning in een aangewezen straat kan de burgemeester sluiten. Pas na die
sluiting is het verboden het bedrijf te betreden (lid 10). -/
example :
    let k : Art2_38a_Activiteit := { activiteit := "kapper", locatie := "Raadhuislaan" }
    let b : Art2_38a_Aanwijzing :=
      { besluit := voorbeeldAanwijzing, bereik := .gebouwOfGebied none, onderDruk := true }
    let e : Art2_38a_Betrokkene := { naam := "A", voorRekeningEnRisico := true }
    let s : Art2_38a_Situatie :=
      { activiteit := k, vergunning := some { activiteiten := ["kapper"], beheerders := ["A"], verleend := 0 },
        betrokkenen := [(e, true)], aanwezigen := ["A"] }
    let d := voorbeelddag.nr
    art2_38a_lid9_kanSluiten [b] s d = false ∧
    art2_38a_lid9_kanSluiten [b] { s with leefbaarheidNadeligOfDreiging := true } d = false ∧
    art2_38a_lid9_kanSluiten [b]
      { s with leefbaarheidNadeligOfDreiging := true, doorWijzeVanExploitatie := true } d = true ∧
    art2_38a_lid9_kanSluiten [b] { s with aanwezigen := ["B"] } d = true ∧
    art2_38a_lid9_kanSluiten [b] { s with betrokkenen := [({ e with slechtLevensgedrag := true }, true)] } d
      = true ∧
    art2_38a_lid9_kanSluiten [b] { s with vergunning := none } d = true ∧
    art2_38a_lid10_verboden [b] (some ({ s with vergunning := none }, d)) (d + 1) true false = true ∧
    art2_38a_lid10_verboden [b] (some (s, d)) (d + 1) true false = false ∧
    art2_38a_lid10_verboden [b] (some ({ s with vergunning := none }, d)) (d - 1) true false = false := by
  decide +kernel

/-- Het gebruik van een vergunning, voor lid 11. -/
@[artikel "2:38a"]
structure Art2_38a_Gebruik where
  /-- a: de exploitatie is feitelijk beëindigd of overgedragen. -/
  beeindigdOfOvergedragen : Bool := false
  /-- De dagen waarop van de vergunning gebruik is gemaakt. -/
  gebruiktOp : List Dag := []
  /-- c: dat er geen gebruik is gemaakt, komt door overmacht. -/
  overmacht : Bool := false
  deriving DecidableEq, Repr

/-- APV 2:38a lid 11: op dag `nu` is de vergunning vervallen: (a) beëindigd of overgedragen; (b) zes maanden
na het onherroepelijk worden nog niet gebruikt; (c) een jaar lang niet gebruikt, behalve bij overmacht. Het
jaar loopt vanaf de verlening of het laatste gebruik. -/
@[artikel "2:38a" 11]
def art2_38a_lid11_vervallen (v : Art2_38a_Vergunning) (g : Art2_38a_Gebruik) (nu : Dag) : Bool :=
  g.beeindigdOfOvergedragen ||
    v.onherroepelijk.any (fun o => decide (Kalender.maandenLater o 6 < nu) &&
      !g.gebruiktOp.any fun d => decide (d ≤ Kalender.maandenLater o 6)) ||
    (!g.overmacht && (v.verleend :: g.gebruiktOp).all fun d => decide (Kalender.jarenLater d 1 < nu))

/-- Een vergunning die op 9 februari 2024 onherroepelijk werd, vervalt na 9 augustus als zij niet is
gebruikt. Bij gebruik op 1 maart 2024 vervalt zij na 1 maart 2025, behalve bij overmacht. -/
theorem art2_38a_lid11_termijnen :
    let v : Art2_38a_Vergunning :=
      { activiteiten := ["kapper"], beheerders := [], verleend := voorbeelddag.nr - 60, onherroepelijk := some voorbeelddag.nr }
    let g : Art2_38a_Gebruik := { gebruiktOp := [(⟨2024, 3, 1⟩ : Datum).nr] }
    art2_38a_lid11_vervallen v {} (⟨2024, 8, 9⟩ : Datum).nr = false ∧
    art2_38a_lid11_vervallen v {} (⟨2024, 8, 10⟩ : Datum).nr = true ∧
    art2_38a_lid11_vervallen v g (⟨2025, 3, 1⟩ : Datum).nr = false ∧
    art2_38a_lid11_vervallen v g (⟨2025, 3, 2⟩ : Datum).nr = true ∧
    art2_38a_lid11_vervallen v { g with overmacht := true } (⟨2025, 3, 2⟩ : Datum).nr = false := by
  decide +kernel

/-- APV 2:38a lid 14: geen beschikking van rechtswege (paragraaf 4.1.3.3 Awb). -/
@[artikel "2:38a" 14]
def art2_38a_lid14_lexSilentioPositivo : Dienstenwet.Regeling := .nietVanToepassing

end Wetgeving.APVNissewaard2020.H2
