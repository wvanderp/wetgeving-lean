import Basis.Kalender
import Wetgeving.Rijk.WetOpDeRechterlijkeIndeling.H01.Arrondissementen
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H01.Begrippen
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek1.Rechtsmiddelen

/-!
# Wet op de rechterlijke organisatie, art. 42–46b en 60–62b: waarover rechtbank en gerechtshof oordelen

Bron: BWBR0001830, toestand 2023-07-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0001830/2024-02-09>
-/

namespace Wetgeving.WetOpDeRechterlijkeOrganisatie

open Wetgeving.WetOpDeRechterlijkeIndeling (Rechtbank Gerechtshof Gemeente)

/-! ## De rechtbank in eerste aanleg (art. 42–46b) -/

/-- Art. 42: de rechtbanken oordelen in eerste aanleg over alle burgerlijke zaken, behalve waar de wet een
uitzondering maakt. -/
@[artikel "42"]
def art42_rechtbank (burgerlijkeZaak wettelijkeUitzondering : Prop) : Prop :=
  burgerlijkeZaak ∧ ¬ wettelijkeUitzondering

/-- De soorten zaken van art. 42–45. -/
@[artikel "42", artikel "43", artikel "44", artikel "45" 1]
inductive Rechtsgebied where
  | burgerlijk | straf | bestuursrecht | belasting
  deriving DecidableEq, Repr

/-- Wat een andere wet over de zaak zegt. -/
@[artikel "42", artikel "43", artikel "44", artikel "45" 1]
structure Wettoedeling where
  /-- Een uitzondering die de zaak bij de rechtbank weghaalt (art. 42 en 45). -/
  uitzondering : Bool := false
  /-- De wet draagt de zaak aan de rechtbank op (art. 43 en 44). -/
  opgedragen : Bool := false
  deriving DecidableEq, Repr

/-- **Art. 42–45: neemt de rechtbank in eerste aanleg kennis van de zaak?** Burgerlijke zaken en strafzaken altijd, tenzij; bestuurs- en
belastingzaken nooit, tenzij. -/
@[artikel "42", artikel "43", artikel "44", artikel "45" 1]
def Rechtsgebied.eersteAanlegRechtbank (g : Rechtsgebied) (w : Wettoedeling) : Bool :=
  match g with
  | .burgerlijk | .straf => !w.uitzondering
  | .bestuursrecht | .belasting => w.opgedragen

/-- **Zwijgt de wet, dan is de rechtbank bevoegd voor burgerlijke zaken en strafzaken, en niet voor bestuurs- en belastingzaken.** -/
theorem zwijgendeWet (g : Rechtsgebied) : g.eersteAanlegRechtbank {} = (g == .burgerlijk || g == .straf) := by cases g <;> rfl

/-- De Bool-lezing komt overeen met `art42_rechtbank`. -/
theorem art42_overeen (u : Bool) : art42_rechtbank True (u = true) ↔ Rechtsgebied.burgerlijk.eersteAanlegRechtbank { uitzondering := u } = true := by
  cases u <;> simp [art42_rechtbank, Rechtsgebied.eersteAanlegRechtbank]

vereist AlgemeneWetInzakeRijksbelastingen art "26" voor Rechtsgebied.eersteAanlegRechtbank
  omdat "art. 44: de belastingzaken die aan de rechtbank zijn opgedragen"

/-- Art. 45 lid 2 en 76 lid 3: wie de strafzaak behandelt, oordeelt ook over de vordering van de benadeelde partij. -/
@[artikel "45" 2]
def art45_lid2_benadeeldePartij (kenntVanStrafzaak : Bool) : Bool := kenntVanStrafzaak

/-- Art. 46 en 60 lid 3: rechters- en raadsheren-commissarissen voor strafzaken. De rechtbank wijst ze aan, het hof kan dat doen. Zij komen
uit de rechters van het eigen gerecht. -/
@[artikel "46", artikel "60" 3]
def commissarisAanwijzen (g : Gerecht) (a : Ambt) (werktBijGerecht : Bool) : Bool :=
  g != .hogeRaad && a.metRechtspraakBelast && a.gerecht == some g && werktBijGerecht

/-- Of een aanwijzing verplicht is: bij de rechtbank wel ("wijst aan"), bij het hof niet ("kan"). -/
@[artikel "46", artikel "60" 3]
def commissarisVerplicht (g : Gerecht) : Bool := g == .rechtbank

/-! ### Tijdelijk naar een ander gerecht (art. 46a, 46b, 62a en 62b) -/

/-- Een aanwijzing van de minister dat de zittingsplaatsen van een gerecht ook zittingsplaatsen van een ander gerecht zijn. -/
@[artikel "46a" 1, artikel "46a" 2, artikel "62a" 1, artikel "62a" 2]
structure Capaciteitsaanwijzing where
  /-- Het gerecht dat te weinig zittingscapaciteit heeft. -/
  capaciteit : Zittingscapaciteit
  noodzakelijk : Bool
  raadGehoord : Bool
  strafzaken : Bool
  collegePgGehoord : Bool
  gepubliceerd : Bool
  ingang : Dag
  /-- De laatste dag. -/
  tot : Dag
  /-- De laatste dag na de verlenging, als die er is. -/
  verlengdTot : Option Dag := none
  deriving DecidableEq, Repr

/-- Lid 1, 3, 4 en 5: is de aanwijzing (of de verlenging) goed tot stand gekomen? Lid 5 noemt voor een verlenging alleen lid 3 en 4. -/
@[artikel "46a" 1, artikel "46a" 3, artikel "46a" 4, artikel "46a" 5, artikel "62a" 1, artikel "62a" 3, artikel "62a" 4, artikel "62a" 5]
def Capaciteitsaanwijzing.toegestaan (a : Capaciteitsaanwijzing) : Bool :=
  a.capaciteit.gebrek && a.noodzakelijk && a.raadGehoord && (!a.strafzaken || a.collegePgGehoord) && a.gepubliceerd

/-- Lid 2: ten hoogste drie jaar, en eenmaal verlengd met ten hoogste een jaar. -/
@[artikel "46a" 2, artikel "62a" 2]
def Capaciteitsaanwijzing.duurToegestaan (a : Capaciteitsaanwijzing) : Bool :=
  decide (a.tot < Kalender.jarenLater a.ingang 3) && a.verlengdTot.all fun v => decide (v < Kalender.jarenLater (a.tot + 1) 1)

/-- Een aanwijzing van 1 januari 2021 tot en met 31 december 2023 kan nog tot en met 31 december 2024 doorlopen, en geen dag langer. -/
example :
    let a : Capaciteitsaanwijzing := ⟨⟨false, true, true⟩, true, true, false, false, true, Datum.nr ⟨2021, 1, 1⟩, Datum.nr ⟨2023, 12, 31⟩,
      some (Datum.nr ⟨2024, 12, 31⟩)⟩
    a.toegestaan = true ∧ a.duurToegestaan = true ∧ { a with verlengdTot := some (Datum.nr ⟨2025, 1, 1⟩) }.duurToegestaan = false := by
  decide +kernel

/-- Art. 46b en 62b: een gerecht kan een zaak verwijzen naar een ander gerecht van dezelfde soort, als het zelf bij de zaak betrokken is en
behandeling elders gewenst vindt. -/
@[artikel "46b", artikel "62b"]
def art46b_verwijzen (betrokkenheidGerecht elders_gewenst : Bool) : Bool := betrokkenheidGerecht && elders_gewenst

/-! ## Het gerechtshof (art. 60–62) -/

/-- Art. 60 lid 1: de gerechtshoven oordelen in hoger beroep over de daarvoor vatbare vonnissen, beschikkingen en uitspraken in
burgerlijke zaken, strafzaken en belastingzaken van de rechtbanken in hun ressort. -/
@[artikel "60" 1]
def art60_lid1_gerechtshof (vatbaarVoorHogerBeroep rechtbankInRessort : Bool) : Bool :=
  vatbaarVoorHogerBeroep && rechtbankInRessort

/-- Art. 60 lid 1: gewone bestuursrechtelijke zaken staan er niet bij. -/
@[artikel "60" 1]
def Rechtsgebied.hogerBeroepBijHof : Rechtsgebied → Bool
  | .bestuursrecht => false
  | _ => true

/-- Het hof dat over een vonnis van deze rechtbank oordeelt. -/
@[artikel "60" 1]
def art60_lid1_hof (g : Rechtsgebied) (vatbaar : Bool) (r : Rechtbank) : Option Gerechtshof :=
  if art60_lid1_gerechtshof (vatbaar && g.hogerBeroepBijHof) true then some r.ressort else none

/-- **Er is precies één hof waar het hoger beroep terechtkan.** -/
theorem art60_eenHof (r : Rechtbank) (h : Gerechtshof) :
    art60_lid1_gerechtshof true (r.ressort == h) = true ↔ art60_lid1_hof .burgerlijk true r = some h := by
  simp [art60_lid1_gerechtshof, art60_lid1_hof, Rechtsgebied.hogerBeroepBijHof]

/-- Een strafzaak uit Nissewaard gaat van de rechtbank Rotterdam naar het hof Den Haag. -/
example : (Gemeente.arrondissement ⟨"Nissewaard", .zuidHolland⟩).bind (art60_lid1_hof .straf true) = some .denHaag := by decide +kernel

/-- Art. 60 lid 2: hoger beroep over de vordering van de benadeelde partij in een strafzaak, als die meer dan € 1.750 bedraagt. -/
@[artikel "60" 2]
def art60_lid2_benadeeldePartij (centen : Nat) : Bool := decide (175000 < centen)

/-- **De grens is dezelfde als in een gewone civiele zaak** (art. 332 Wetboek van Burgerlijke Rechtsvordering), zodat de keuze voor het
strafproces geen hoger beroep kost. -/
theorem art60_lid2_zoalsCiviel (c : Nat) :
    art60_lid2_benadeeldePartij c = WetboekVanBurgerlijkeRechtsvordering.art332_lid1_appellabel (.bepaald c) := rfl

/-- Een overeenkomst om een zaak meteen aan het hof voor te leggen (art. 62). -/
@[artikel "62" 1, artikel "62" 2]
structure Prorogatie where
  burgerlijkeZaak : Bool
  vatbaarVoorHogerBeroep : Bool
  /-- Partijen kwamen het overeen bij de aanvang van het geding. -/
  overeengekomenBijAanvang : Bool
  /-- Het is het hof dat in hoger beroep bevoegd zou zijn. -/
  bijBevoegdHof : Bool
  /-- Lid 2: de zaak staat ter vrije bepaling van partijen. -/
  vrijeBepaling : Bool
  deriving DecidableEq, Repr

/-- Art. 62: het hof oordeelt in eerste aanleg en tevens in hoogste ressort. -/
@[artikel "62" 1, artikel "62" 2]
def Prorogatie.mogelijk (p : Prorogatie) : Bool :=
  p.burgerlijkeZaak && p.vatbaarVoorHogerBeroep && p.overeengekomenBijAanvang && p.bijBevoegdHof && p.vrijeBepaling

/-- **Een kleine zaak kan niet rechtstreeks naar het hof**: een geldvordering tot en met € 1.750 is niet vatbaar voor hoger beroep. -/
theorem prorogatie_kleineZaak (p : Prorogatie) (c : Nat) (h : c ≤ 175000)
    (hp : p.vatbaarVoorHogerBeroep = WetboekVanBurgerlijkeRechtsvordering.art332_lid1_appellabel (.bepaald c)) : p.mogelijk = false := by
  have : ¬ 175000 < c := by omega
  simp [Prorogatie.mogelijk, hp, WetboekVanBurgerlijkeRechtsvordering.art332_lid1_appellabel, this]

end Wetgeving.WetOpDeRechterlijkeOrganisatie
