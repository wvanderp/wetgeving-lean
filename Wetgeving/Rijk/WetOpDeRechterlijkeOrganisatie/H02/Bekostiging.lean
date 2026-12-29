import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Jaarrekening
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H01.Begrippen
import Basis.Kalender

/-!
# Wet op de rechterlijke organisatie: geld voor de rechtspraak (art. 29–35a en 97–104a)

De minister financiert de Raad, de Raad de gerechten. De wet regelt beide lagen bijna gelijk; `Begrotingslaag` zegt om welke het gaat.

Bron: BWBR0001830, toestand van 1 juli 2025.
<https://wetten.overheid.nl/BWBR0001830/2025-07-01>
-/

namespace Wetgeving.WetOpDeRechterlijkeOrganisatie

/-- Tussen wie het geld gaat. -/
@[artikel "29" 1, artikel "100"]
inductive Begrotingslaag where
  /-- Van Onze Minister aan de Raad, voor de Raad en de gerechten samen (art. 100). -/
  | raad
  /-- Van de Raad aan een gerecht (art. 29). -/
  | gerecht
  deriving DecidableEq, Repr

/-- Stappen in de jaarlijkse cyclus. -/
@[artikel "30", artikel "31", artikel "33", artikel "35", artikel "98", artikel "99", artikel "101", artikel "102", artikel "103", artikel "104"]
inductive Begrotingsstap where
  /-- Art. 98: het voorstel van de Raad aan de minister. -/
  | begrotingsvoorstel
  /-- Art. 99: de minister stelt de departementale begroting op. -/
  | departementaleBegroting
  /-- Art. 101: het voorlopige budget voor de Raad, na indiening bij de Afdeling advisering van de Raad van State. -/
  | voorlopigBudgetRaad
  /-- Art. 30: het voorlopige budget voor elk gerecht. -/
  | voorlopigBudgetGerecht
  /-- Art. 31 en 102: jaarplannen. -/
  | jaarplannen
  /-- Art. 103: na vaststelling van de rijksbegroting. -/
  | definitiefBudgetRaad
  /-- Art. 33. -/
  | definitiefBudgetGerecht
  /-- Art. 35 en 104: het verslag over het afgelopen jaar. -/
  | verslagen
  deriving DecidableEq, Repr

/-! ## Het voorstel en de rijksbegroting (art. 98 en 99) -/

/-- Wat er na het overleg over een onderdeel van het voorstel ligt (art. 99). Bedragen in euro. -/
@[artikel "99" 1, artikel "99" 2, artikel "99" 3]
structure Begrotingsonderdeel where
  voorstelRaad : Nat
  wensMinister : Nat
  /-- Lid 2: de minister kan zich niet verenigen met het voorstel, met het oog op een rechtmatig en doelmatig beheer. -/
  bezwaarBeheer : Bool
  /-- Lid 2: hij heeft het gemeld en overlegd. -/
  overlegGevoerd : Bool
  /-- Het overleg leidde tot dit bedrag. -/
  overeengekomen : Option Nat
  /-- Lid 3: hij houdt overwegende bezwaren. -/
  overwegendBezwaar : Bool
  deriving DecidableEq, Repr

/-- Art. 99 lid 1–3: welk bedrag komt in de departementale begroting? -/
@[artikel "99" 1, artikel "99" 2, artikel "99" 3]
def Begrotingsonderdeel.inBegroting (o : Begrotingsonderdeel) : Nat :=
  match o.overeengekomen with
  | some b => b
  | none => if o.bezwaarBeheer && o.overlegGevoerd && o.overwegendBezwaar then o.wensMinister else o.voorstelRaad

/-- **Zonder overleg moet de minister het voorstel van de Raad overnemen**, wat hij er ook van vindt. -/
theorem art99_eerstOverleg (o : Begrotingsonderdeel) (h : o.overeengekomen = none) (h' : o.overlegGevoerd = false) :
    o.inBegroting = o.voorstelRaad := by simp [Begrotingsonderdeel.inBegroting, h, h']

/-- Art. 99 lid 4: van het voorstel afwijken kan ook bij de voorschriften; de minister vermeldt ze in de toelichting op het wetsvoorstel. -/
@[artikel "99" 4]
def art99_lid4_voorschriftenAangekondigd (voorschriften inToelichting : List String) : Bool := voorschriften.all inToelichting.contains

vereist Comptabiliteitswet2016 art "2.1" lid 6 voor Begrotingsonderdeel.inBegroting omdat "de departementale begroting"

/-- Het begrotingsvoorstel van de Raad (art. 98). -/
@[artikel "98" 1, artikel "98" 2, artikel "98" 4]
structure Begrotingsvoorstel where
  volgensFinancieringsregels : Bool
  /-- Lid 1: vastgesteld vóór het begrotingsjaar. -/
  voorafgaandAanJaar : Bool
  /-- Lid 1: over zoveel jaren na het begrotingsjaar loopt de meerjarenraming. -/
  jarenRaming : Nat
  overlegGerechten : Bool
  /-- Lid 4: gerechtsdeurwaarders en notarissen betalen mee aan hun tuchtrecht bij het hof Amsterdam en zijn daarover gehoord. -/
  deurwaardersGehoord : Bool
  notarissenGehoord : Bool
  deriving DecidableEq, Repr

/-- Art. 98 lid 1, 2 en 4. -/
@[artikel "98" 1, artikel "98" 2, artikel "98" 4]
def Begrotingsvoorstel.inOrde (b : Begrotingsvoorstel) : Bool :=
  b.volgensFinancieringsregels && b.voorafgaandAanJaar && decide (4 ≤ b.jarenRaming) && b.overlegGerechten && beroepsorganisatiesGehoord
where beroepsorganisatiesGehoord : Bool := b.deurwaardersGehoord && b.notarissenGehoord

vereist Gerechtsdeurwaarderswet art "45" lid 1 voor Begrotingsvoorstel.inOrde omdat "tuchtzaken bij het gerechtshof Amsterdam"
vereist WetOpHetNotarisambt art "107" lid 1 voor Begrotingsvoorstel.inOrde omdat "tuchtzaken bij het gerechtshof Amsterdam"

/-- Waarover de beroepsorganisaties van deurwaarders en notarissen worden gehoord (art. 98 lid 4, 102 lid 2 en 104 lid 2). -/
@[artikel "98" 4, artikel "102" 2, artikel "104" 2]
def beroepsorganisatiesHoren (s : Begrotingsstap) (l : Begrotingslaag) (gaatOverTuchtzakenHofAmsterdam : Bool) : Bool :=
  gaatOverTuchtzakenHofAmsterdam && l == .raad && (s == .begrotingsvoorstel || s == .jaarplannen || s == .verslagen)

/-! ## Toekennen (art. 29, 30, 33, 100, 101 en 103) -/

/-- Een toekenning. -/
@[artikel "29" 1, artikel "100"]
structure Budget where
  bedrag : Nat
  voorschriften : List String := []
  deriving DecidableEq, Repr

/-- Art. 29 lid 1 en 2: een gerecht krijgt een algemeen budget en kan geld krijgen voor specifieke verbeteringen. Aan beide kan de Raad voorschriften
verbinden. -/
@[artikel "29" 1, artikel "29" 2]
def art29_totaal (algemeen : Budget) (specifiek : List Budget) : Budget :=
  ⟨algemeen.bedrag + (specifiek.map (·.bedrag)).sum, algemeen.voorschriften ++ specifiek.flatMap (·.voorschriften)⟩

/-- Art. 30, 33 lid 1, 101 en 103 lid 1: bij de raming hoort uitleg over de berekening; bij het definitieve budget alleen als het van de raming afwijkt. -/
@[artikel "30", artikel "33" 1, artikel "101", artikel "103" 1]
def berekeningUitleggen (definitief : Bool) (geraamd toegekend : Nat) : Bool := !definitief || geraamd != toegekend

/-- Wat er met de begroting gebeurt als het budget bekend is. -/
@[artikel "33" 2, artikel "33" 3, artikel "103" 2, artikel "103" 3]
inductive Begrotingswijziging where
  | verplicht | mogelijk | teLaat
  deriving DecidableEq, Repr

/-- Art. 33 lid 2 en 3 en 103 lid 2 en 3: wijkt het budget af, dan moet de begroting worden gewijzigd; andere wijzigingen kunnen tot het einde van het
begrotingsjaar. -/
@[artikel "33" 2, artikel "33" 3, artikel "103" 2, artikel "103" 3]
def begrotingWijzigen (geraamd toegekend : Nat) (begrotingsjaar : Nat) (dag : Dag) : Begrotingswijziging :=
  if geraamd ≠ toegekend then .verplicht else if dag ≤ Datum.nr ⟨begrotingsjaar, 12, 31⟩ then .mogelijk else .teLaat

/-- Art. 33 lid 5 en 103 lid 4: uitgaven blijven binnen de vastgestelde of gewijzigde begroting. -/
@[artikel "33" 5, artikel "103" 4]
def binnenBegroting (begroting : Nat) (uitgaven : List Nat) : Bool := decide (uitgaven.sum ≤ begroting)

/-- Art. 33 lid 4: alleen een gerecht moet wijzigingen melden, aan de Raad. Voor de Raad staat zo'n melding aan de minister er niet. -/
@[artikel "33" 4]
def wijzigingMelden : Begrotingslaag → Bool
  | .gerecht => true
  | .raad => false

/-! ## Jaarplan en verslag (art. 31, 32 lid 1, 35, 102 en 104) -/

/-- Onderdelen van een jaarplan. -/
@[artikel "31" 1, artikel "102" 1]
inductive Planonderdeel where
  | activiteiten | begroting
  /-- Voor ten minste vier jaren na het begrotingsjaar. -/
  | meerjarenraming
  deriving DecidableEq, Repr

/-- Art. 31 lid 1 en 102 lid 1: wat erin moet. -/
@[artikel "31" 1, artikel "102" 1]
def Begrotingslaag.jaarplan : Begrotingslaag → List Planonderdeel
  | .gerecht => [.activiteiten, .begroting, .meerjarenraming]
  | .raad => [.activiteiten, .begroting]

/-- **De meerjarenraming van een gerecht staat in zijn jaarplan, die van de Raad niet**: die hoort bij het begrotingsvoorstel (art. 98 lid 1). -/
theorem meerjarenraming_plaats : Planonderdeel.meerjarenraming ∈ Begrotingslaag.gerecht.jaarplan ∧
    Planonderdeel.meerjarenraming ∉ Begrotingslaag.raad.jaarplan := by decide

/-- Art. 32 lid 1 en 102 lid 3: de begroting sluit aan bij het geraamde budget. Gelezen als: de lasten zijn niet hoger dan de raming. -/
@[artikel "32" 1, artikel "102" 3]
def sluitAanBijRaming (lasten geraamd : Nat) : Bool := decide (lasten ≤ geraamd)

/-- Wie het stuk krijgt, na wie het vaststelt (art. 31 lid 4, 35 lid 1, 98 lid 3, 102 lid 4 en 104 lid 1). -/
@[artikel "31" 4, artikel "35" 1, artikel "98" 3, artikel "102" 4, artikel "104" 1]
inductive Stukontvanger where
  | raad | minister | statenGeneraal
  deriving DecidableEq, Repr

/-- De weg van jaarplan en verslag, elk vóór een tijdstip dat de eerste ontvanger bepaalt. -/
@[artikel "31" 4, artikel "35" 1, artikel "102" 4, artikel "104" 1]
def Begrotingslaag.ontvangers : Begrotingslaag → List Stukontvanger
  | .gerecht => [.raad]
  | .raad => [.minister, .statenGeneraal]

/-- **Het jaarplan van een afzonderlijk gerecht bereikt het parlement niet langs deze weg**, dat van de Raad onverwijld. -/
theorem statenGeneraal_alleenRaad (l : Begrotingslaag) : Stukontvanger.statenGeneraal ∈ l.ontvangers ↔ l = .raad := by cases l <;> decide

/-- Onderdelen van het verslag (art. 35 lid 2 en 3 en 104 lid 3, 4 en 6). -/
@[artikel "35" 2, artikel "104" 3, artikel "104" 6]
structure Verslag where
  /-- Over het voorafgaande begrotingsjaar, met begroting en wijzigingen. -/
  jaarrekening : Bool
  /-- Met een vergelijking met het jaarplan en, bij een gerecht, de financieringsregels (art. 35 lid 5) of, bij de Raad, de plannen en verslagen van de
  gerechten (art. 104 lid 5). -/
  jaarverslag : Bool
  overigeGegevens : Bool
  /-- Art. 104 lid 6: van wie de verklaring over getrouwheid en rechtmatigheid is, met rapport over het beheer. Het moet een accountant zijn als bedoeld in
  art. 2:393 lid 1 BW. -/
  accountantsverklaring : Option BurgerlijkWetboek.Controleur := none
  /-- Art. 104 lid 6: bedongen is dat de minister de controlerapporten mag inzien. -/
  inzageMinister : Bool := false
  /-- Art. 97 lid 4: aandacht voor de financieringsregels en de kwaliteit. -/
  toepassingFinancieringsregels : Bool := false
  deriving DecidableEq, Repr

/-- Art. 35 en 104: is het verslag volledig? Een accountant is alleen bij de Raad voorgeschreven. -/
@[artikel "35" 2, artikel "35" 3, artikel "35" 5, artikel "97" 4, artikel "104" 3, artikel "104" 4, artikel "104" 5, artikel "104" 6]
def Verslag.volledig (v : Verslag) : Begrotingslaag → Bool
  | .gerecht => v.jaarrekening && v.jaarverslag && v.overigeGegevens
  | .raad => v.jaarrekening && v.jaarverslag && v.overigeGegevens && v.accountantsverklaring.any (·.bevoegd) && v.inzageMinister && v.toepassingFinancieringsregels

/-- Wie iets mag voorschrijven over de inrichting (art. 31 lid 3, 35 lid 7 en 104 lid 7): de Raad over plan en verslag van een gerecht, de minister over hoe
ver en hoe diep de accountant controleert. -/
@[artikel "31" 3, artikel "35" 7, artikel "104" 7]
def magInrichtingAanwijzen (door : Begrotingslaag) (accountantscontrole : Bool) : Bool :=
  match door with
  | .gerecht => !accountantscontrole
  | .raad => accountantscontrole

/-- Art. 31 lid 5: de president ziet binnen het bestuur toe op de uitvoering van het jaarplan. -/
@[artikel "31" 5]
def toezichtJaarplan : String := "president"

/-! ## Contracten (art. 35a en 104a) -/

/-- Art. 35a lid 1 en 104a lid 1: wie handelt namens de Staat? `uitEigenBegroting`: de handeling vloeit voort uit het deel van de begroting dat het bestuur of
de Raad beheert. -/
@[artikel "35a" 1, artikel "104a" 1]
inductive Rechtshandelaar where
  | minister | andereMinister | gerechtsbestuur | raadVoorDeRechtspraak
  deriving DecidableEq, Repr

@[inherit_doc Rechtshandelaar, artikel "35a" 1, artikel "104a" 1]
def namensDeStaat (l : Begrotingslaag) (uitEigenBegroting andereMinisterBijWet : Bool) : Rechtshandelaar :=
  if andereMinisterBijWet then .andereMinister else if uitEigenBegroting then
    match l with
    | .gerecht => .gerechtsbestuur
    | .raad => .raadVoorDeRechtspraak
  else .minister

/-- Zo sluit een rechtbank zelf een contract over schoonmaak, namens de Staat en zonder de minister. -/
example : namensDeStaat .gerecht true false = .gerechtsbestuur := rfl

/-- Art. 35a lid 2 en 104a lid 2: de regels voor volmacht en het toezicht van de minister van Financiën blijven gelden. -/
@[artikel "35a" 2, artikel "104a" 2]
def overeenkomstigVanToepassing : List String := ["art. 10:12 Awb", "art. 4.12 lid 1 Comptabiliteitswet 2016", "art. 4.12 lid 4 Comptabiliteitswet 2016"]

vereist Comptabiliteitswet2016 art "4.6" lid 1 voor namensDeStaat omdat "normaal handelt de minister"
vereist Comptabiliteitswet2016 art "4.12" lid 1 voor overeenkomstigVanToepassing omdat "toezicht door de minister van Financiën"

end Wetgeving.WetOpDeRechterlijkeOrganisatie
