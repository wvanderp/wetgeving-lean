import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.Subsidieverlening
import Wetgeving.Rijk.Comptabiliteitswet2016.H02.Begrotingsfonds
import Wetgeving.Rijk.KaderwetSubsidiesIenM.Subsidies

/-!
# Waterwet, art. 7.22a–7.22d: het deltafonds

Bron: BWBR0025458, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0025458/2026-01-01>
-/

namespace Wetgeving.Waterwet

/-- Waarvoor het deltafonds bestaat (art. 7.22a lid 2). -/
@[artikel "7.22a" 2]
inductive Fondsdoel where
  /-- a. -/
  | overstroming
  /-- a: te veel water zonder overstroming, zoals een ondergelopen straat na een wolkbreuk. -/
  | wateroverlast
  /-- a. -/
  | waterschaarste
  /-- b: chemische of ecologische kwaliteit van watersystemen. -/
  | waterkwaliteit
  /-- c. -/
  | gegevens
  /-- c. -/
  | onderzoek
  deriving DecidableEq, Repr

/-- Art. 7.22a lid 1 en 2 en 7.22b: het deltafonds als begrotingsfonds. `financien`: de minister van Financiën heeft de wet mede ondertekend. -/
@[artikel "7.22a" 1, artikel "7.22a" 2, artikel "7.22b" 1, artikel "7.22b" 2]
def deltafonds (financien : Bool) : Comptabiliteitswet2016.Begrotingsfonds := ⟨true, true, financien, true, true, true⟩

/-- Hoe geld uit het fonds wordt besteed (art. 7.22d lid 1, 2 en 5). -/
@[artikel "7.22d" 1, artikel "7.22d" 2, artikel "7.22d" 5]
inductive Bestedingswijze where
  /-- Lid 1: het Rijk doet de uitgave zelf. `werkVanRijk`: het gaat om een waterstaatswerk dat het Rijk beheert of zal beheren. -/
  | uitgave (werkVanRijk : Bool)
  /-- Lid 2: subsidie van de minister. -/
  | subsidie (werkVanRijk : Bool)
  /-- Lid 5: in het buitenlandse deel van een stroomgebied; `eemsMaasRijnSchelde`. -/
  | buitenland (eemsMaasRijnSchelde : Bool)
  deriving DecidableEq, Repr

/-- Art. 7.22d lid 1, 2, 5 en 7: op welk lid de besteding rust. Past zij niet in lid 1, 2 of 5, dan blijft het vangnet van lid 7 over: andere uitgaven en subsidies "in het kader van het bereiken van de doelen". -/
@[artikel "7.22d" 1, artikel "7.22d" 2, artikel "7.22d" 5, artikel "7.22d" 7]
def Bestedingswijze.lid (b : Bestedingswijze) (d : Fondsdoel) : Nat :=
  match b, d with
  | .uitgave true, .overstroming | .uitgave true, .waterschaarste => 1
  | .uitgave _, .waterkwaliteit | .uitgave _, .gegevens | .uitgave _, .onderzoek => 1
  | .subsidie false, .overstroming | .subsidie false, .waterschaarste => 2
  | .subsidie _, .waterkwaliteit | .subsidie _, .onderzoek => 2
  | .buitenland true, _ => 5
  | _, _ => 7

/-- **Wateroverlast staat wel in het doel van het fonds, maar in geen van de lijsten met uitgaven in Nederland.** Tegen ondergelopen straten kan alleen worden betaald uit het vangnet van lid 7; langs de Maas in België staat het wel met zoveel woorden in de wet. -/
theorem wateroverlast_vangnet (r : Bool) : (Bestedingswijze.uitgave r).lid .wateroverlast = 7 ∧ (Bestedingswijze.subsidie r).lid .wateroverlast = 7 ∧ (Bestedingswijze.buitenland true).lid .wateroverlast = 5 ∧ (Bestedingswijze.subsidie r).lid .gegevens = 7 := by cases r <;> decide

/-- **Aan zijn eigen dijken betaalt het Rijk zelf, aan die van een waterschap geeft het subsidie.** Bij waterkwaliteit en onderzoek kan het allebei. -/
theorem besteding_rijkOfWaterschap (r : Bool) : ((Bestedingswijze.uitgave r).lid .overstroming = 1 ↔ r = true) ∧ ((Bestedingswijze.subsidie r).lid .overstroming = 2 ↔ r = false) ∧ ((Bestedingswijze.uitgave r).lid .waterschaarste = 1 ↔ r = true) ∧ ((Bestedingswijze.subsidie r).lid .waterschaarste = 2 ↔ r = false) ∧
    [Fondsdoel.waterkwaliteit, .onderzoek].all (fun d => (Bestedingswijze.uitgave r).lid d == 1 && (Bestedingswijze.subsidie r).lid d == 2) = true ∧ (Bestedingswijze.uitgave r).lid .gegevens = 1 ∧ (Bestedingswijze.buitenland false).lid .overstroming = 7 := by cases r <;> decide

/-- Een ontvangst van het fonds (art. 7.22c). -/
@[artikel "7.22c"]
inductive Ontvangst where
  /-- a: ten laste van de begroting van Infrastructuur en Waterstaat. -/
  | begrotingIenW
  /-- b. -/
  | andereRijksbegroting
  /-- c: bijdragen van derden, zoals de waterschappen (art. 7.24). -/
  | derden
  /-- d. -/
  | anders (voorDoelenFonds : Bool)
  deriving DecidableEq, Repr

/-- Art. 7.22c: hoort het geld in het fonds? -/
@[artikel "7.22c"]
def Ontvangst.hoortInFonds : Ontvangst → Bool
  | .begrotingIenW | .andereRijksbegroting | .derden => true
  | .anders voorDoelen => voorDoelen

/-- Art. 7.24 lid 2, R1 en R2: telt deze ontvangst mee voor de bijdrage van de waterschappen? Alleen geld van het Rijk, onder a of b. -/
@[artikel "7.24" 2]
def Ontvangst.teltVoorBijdrage : Ontvangst → Bool
  | .begrotingIenW | .andereRijksbegroting => true
  | .derden | .anders _ => false

/-- Het deltafonds voldoet aan de Comptabiliteitswet als Financiën meetekende, en wat over is blijft in het fonds. De eigen bijdrage van de waterschappen telt niet mee als grondslag voor diezelfde bijdrage. -/
theorem deltafonds_begrotingsfonds (f b : Bool) : (deltafonds f).voldoet = f ∧ Ontvangst.derden.hoortInFonds = true ∧ Ontvangst.derden.teltVoorBijdrage = false ∧ Ontvangst.begrotingIenW.teltVoorBijdrage = true ∧ Ontvangst.andereRijksbegroting.teltVoorBijdrage = true ∧
    (Ontvangst.anders b).hoortInFonds = b ∧ (Ontvangst.anders b).teltVoorBijdrage = false ∧ Comptabiliteitswet2016.art2_11_lid4_beginstand 1500 1400 = 100 := by cases f <;> cases b <;> decide

/-- Art. 7.22d lid 6: kosten van de deltacommissaris die uit het fonds komen. -/
@[artikel "7.22d" 6]
inductive KostenDeltacommissaris where
  | bureau | huisvestingBureau | taakvervulling
  /-- Een uitgave die niets met zijn taak te maken heeft. -/
  | ander
  deriving DecidableEq, Repr

@[inherit_doc KostenDeltacommissaris, artikel "7.22d" 6]
def KostenDeltacommissaris.uitFonds (k : KostenDeltacommissaris) : Bool := k != .ander

/-- Art. 7.22d lid 4: moet de subsidie onder het begrotingsvoorbehoud van art. 4:34 lid 1 Awb worden verleend? Ja, zolang de begroting niet vaststaat. -/
@[artikel "7.22d" 4]
def art7_22d_lid4_voorbehoudVerplicht (b : Awb.Begrotingsvoorbehoud) : Bool := b.begrotingNogNietVast

/-- **Wat de Awb toestaat, is hier verplicht.** Een voorbehoud kan volgens de Awb als de begroting nog niet vaststaat; bij het deltafonds moet het dan. Het kan ook altijd, want deze wet verzet zich er niet tegen. -/
theorem voorbehoud_verplicht (b : Awb.Begrotingsvoorbehoud) (h : b.voorschriftVerzetZich = false) (k : KostenDeltacommissaris) : art7_22d_lid4_voorbehoudVerplicht b = b.toegestaan ∧ (k.uitFonds = false ↔ k = .ander) := by
  refine ⟨by simp [art7_22d_lid4_voorbehoudVerplicht, Awb.Begrotingsvoorbehoud.toegestaan, h], by cases k <;> decide⟩

/-- Art. 7.22d lid 3 en 7.23 lid 3: geldt titel 4.2 Awb voor deze subsidie? Via art. 2 van de Kaderwet ook als alleen waterschappen haar kunnen krijgen. -/
@[artikel "7.22d" 3, artikel "7.23" 3]
def subsidietitel_geldt (a : Awb.Art4_21_Aanspraak) : Bool := KaderwetSubsidiesIenM.art2_titel4_2_geldt a true

/-- Een subsidie die alleen waterschappen kunnen krijgen (art. 7.23 lid 1: "aan de beheerder"). -/
@[artikel "7.23" 1]
def subsidieAanBeheerder : Awb.Art4_21_Aanspraak := { doorBestuursorgaan := true, voorActiviteitenAanvrager := true, betalingVoorLevering := false, alleenPubliekrechtelijkeRechtspersonen := true }

/-- **Een waterschap dat subsidie krijgt voor een dijk, heeft dezelfde rechten en plichten als een burger.** De Awb zelf sluit subsidies aan alleen overheden uit; lid 3 haalt ze terug. -/
theorem subsidie_waterschapAwb : subsidietitel_geldt subsidieAanBeheerder = true ∧ Awb.titel4_2_geldt subsidieAanBeheerder = false := by decide

/-- Art. 7.22d lid 3: kan de minister de vaststelling intrekken? Ook na vijf jaar, als de subsidie in strijd is met een verdrag (art. 6 Kaderwet). -/
@[artikel "7.22d" 3, artikel "7.23" 3]
def subsidie_magIntrekken (strijdMetVerdrag : Bool) (v : Awb.Subsidievaststelling) (g : Option Awb.Art4_49_Grond) (nu : Dag) : Bool := KaderwetSubsidiesIenM.art6_magIntrekken strijdMetVerdrag v g nu

/-- Zonder grond in de Awb blijft een vastgestelde subsidie staan, tenzij zij verboden staatssteun is. -/
theorem subsidie_intrekken (v : Awb.Subsidievaststelling) (s : Bool) (nu : Dag) : subsidie_magIntrekken s v none nu = s := by cases s <;> simp [subsidie_magIntrekken, KaderwetSubsidiesIenM.art6_magIntrekken, Awb.art4_49_magIntrekken]

end Wetgeving.Waterwet
