import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H09.Ombudsman
import Wetgeving.Rijk.Gemeentewet.H04a.Rekenkamer

/-!
# Gemeentewet, hoofdstuk IVc: de ombudsman (art. 81p–81z)

Bron: BWBR0005416, toestand 1 oktober 2026.
<https://wetten.overheid.nl/BWBR0005416/2026-10-01>

Ontslag en non-activiteit (art. 81q lid 3 en 4) staan naast die van de rekenkamer in `H04a/Rekenkamer.lean`, de eed (art. 81s) in
`H02/Samenstelling.lean`.
-/

namespace Wetgeving.Gemeentewet

/-- Wie verzoekschriften over de gemeente behandelt (art. 81p lid 1). -/
@[artikel "81p" 1]
inductive Klachtinstantie where
  | gemeentelijkeOmbudsman | gemeentelijkeCommissie | gezamenlijkeOmbudsman | gezamenlijkeCommissie
  /-- Doet de raad niets, dan is het de Nationale ombudsman. -/
  | nationaleOmbudsman
  deriving DecidableEq, Repr

vereist AlgemeneWetBestuursrecht art "9:18" lid 1 voor Klachtinstantie omdat "verzoekschriften over een gedraging"
vereist WetNationaleOmbudsman art "1a" voor Klachtinstantie omdat "de Nationale ombudsman is bevoegd als er geen eigen ombudsman is"

/-- Welke ombudsman van art. 9:17 Awb dit is. Een commissie telt daar ook als ombudsman. -/
@[artikel "81p" 1]
def Klachtinstantie.volgensAwb : Klachtinstantie → Awb.Ombudsman
  | .nationaleOmbudsman => .nationaal
  | _ => .decentraal

/-- Alleen zonder eigen voorziening valt de gemeente onder de Nationale ombudsman. Een gemeentelijke of gezamenlijke commissie is
voor titel 9.2 Awb gewoon een ombudsman. -/
theorem Klachtinstantie.alleenZonderEigenNationaal (k : Klachtinstantie) :
    k.volgensAwb = .nationaal ↔ k = .nationaleOmbudsman := by cases k <;> decide

/-- Een besluit om een ombudsman in te stellen of de instelling te beëindigen (art. 81p lid 2 en 3). -/
@[artikel "81p" 2, artikel "81p" 3]
structure Ombudsmanbesluit where
  /-- De dag waarop de instelling ingaat of eindigt. -/
  per : Datum
  verzondenAanNationaleOmbudsman : Datum
  deriving DecidableEq, Repr

/-- Art. 81p lid 2 en 3: alleen per 1 januari, en verzonden vóór 1 juli van het jaar daarvoor. -/
@[artikel "81p" 2, artikel "81p" 3]
def Ombudsmanbesluit.geldig (b : Ombudsmanbesluit) : Bool :=
  b.per.maand == 1 && b.per.dag == 1 && decide (b.verzondenAanNationaleOmbudsman.nr < Datum.nr ⟨b.per.jaar - 1, 7, 1⟩)

/-- Art. 81p lid 2 en 3: de eerste dag waarop een vandaag verzonden besluit kan ingaan. -/
@[artikel "81p" 2, artikel "81p" 3]
def art81p_vroegste (verzonden : Datum) : Datum := if verzonden.maand < 7 then ⟨verzonden.jaar + 1, 1, 1⟩ else ⟨verzonden.jaar + 2, 1, 1⟩

example : ({ per := ⟨2025, 1, 1⟩, verzondenAanNationaleOmbudsman := ⟨2024, 6, 30⟩ } : Ombudsmanbesluit).geldig = true ∧
    ({ per := ⟨2025, 1, 1⟩, verzondenAanNationaleOmbudsman := ⟨2024, 7, 1⟩ } : Ombudsmanbesluit).geldig = false ∧
    art81p_vroegste ⟨2024, 7, 1⟩ = ⟨2026, 1, 1⟩ := by decide +kernel

/-- Art. 81q lid 2 en 81w lid 1 en 3: bij een ombudsman hoort een plaatsvervanger, bij een commissie een voorzitter en een
plaatsvervangend voorzitter, uit de leden. -/
@[artikel "81q" 2, artikel "81w" 1, artikel "81w" 3]
def ombudsmanBezet (commissie : Bool) (plaatsvervanger voorzitterUitLeden vicevoorzitterUitLeden : Bool) : Bool :=
  if commissie then voorzitterUitLeden && vicevoorzitterUitLeden else plaatsvervanger

/-- Art. 81r lid 1: een open norm, zonder lijst: ongewenst voor een goede vervulling van het ambt, of voor zijn onpartijdigheid,
onafhankelijkheid of het vertrouwen daarin. -/
@[artikel "81r" 1]
def art81r_toegestaan (ongewenstVoorAmbt ongewenstVoorOnafhankelijkheid : Bool) : Bool :=
  !ongewenstVoorAmbt && !ongewenstVoorOnafhankelijkheid

/-- Art. 81t lid 2: de ombudsman krijgt van niemand instructies, "noch in het algemeen, noch voor een enkel geval". -/
@[artikel "81t" 2]
def art81t_lid2_instructieMogelijk (_algemeen : Bool) : Bool := false

/-- Art. 81t lid 3: het personeel werkt niet voor een orgaan waarnaar de ombudsman onderzoek kan doen. Anders dan bij de rekenkamer
(art. 81j lid 3) is er geen uitzondering voor de griffie. -/
@[artikel "81t" 3]
def art81t_lid3_toegestaan (ombudsmanKanOrgaanOnderzoeken : Bool) : Bool := !ombudsmanKanOrgaanOnderzoeken

/-- Aan wie het jaarverslag gaat (art. 81u, 81x lid 1 en 81y lid 2). -/
@[artikel "81u", artikel "81x" 1, artikel "81y" 2]
inductive Verslagontvanger where
  | raad
  /-- De vertegenwoordigende organen van alle deelnemers. -/
  | vertegenwoordigendeOrganenDeelnemers
  | nietGeregeld
  deriving DecidableEq, Repr

@[inherit_doc Verslagontvanger, artikel "81u", artikel "81x" 1, artikel "81y" 2]
def Klachtinstantie.verslagAan : Klachtinstantie → Verslagontvanger
  | .gemeentelijkeOmbudsman | .gemeentelijkeCommissie => .raad
  | .gezamenlijkeOmbudsman | .gezamenlijkeCommissie => .vertegenwoordigendeOrganenDeelnemers
  | .nationaleOmbudsman => .nietGeregeld

/-- Met wie de raad een gezamenlijke ombudsman kan instellen (art. 81y lid 1). -/
@[artikel "81y" 1]
inductive Ombudsmandeelnemer where
  | gemeente | provincie | waterschap | openbaarLichaam | gemeenschappelijkOrgaan
  deriving DecidableEq, Repr

/-- Art. 81y lid 1 tegen art. 81l: bij de ombudsman kunnen ook openbare lichamen en gemeenschappelijke organen meedoen, bij de rekenkamer alleen
gemeenten, provincies en (sinds 12 februari 2025) waterschappen. -/
@[artikel "81y" 1]
def Ombudsmandeelnemer.ookBijRekenkamer : Ombudsmandeelnemer → Bool
  | .gemeente | .provincie | .waterschap => true
  | .openbaarLichaam | .gemeenschappelijkOrgaan => false

/-- Eén deelnemer van deze soort, als partner van de gemeente in een gemeenschappelijke rekenkamer; `none`: art. 81l noemt hem niet. -/
@[artikel "81y" 1]
def Ombudsmandeelnemer.alsRekenkamer : Ombudsmandeelnemer → Option Rekenkamerdeelnemers
  | .gemeente => some ⟨1, 0, 0⟩
  | .provincie => some ⟨0, 1, 0⟩
  | .waterschap => some ⟨0, 0, 1⟩
  | _ => none

/-- Met wie men een ombudsman kan delen, kan men ook een rekenkamer delen, behalve met een samenwerkingsverband. -/
theorem Ombudsmandeelnemer.rekenkamer (d : Ombudsmandeelnemer) : d.ookBijRekenkamer = d.alsRekenkamer.any (·.mogelijk) := by cases d <;> decide

/-- Art. 81z: de bepalingen over gemeenschappelijke organen gelden alleen voor zover de aard van de taak zich niet verzet. -/
@[artikel "81z"]
def art81z_wgrGeldt (aardVanTaakVerzetZich : Bool) : Bool := !aardVanTaakVerzetZich

vereist WetGemeenschappelijkeRegelingen art "8" lid 2 voor art81z_wgrGeldt omdat "het gemeenschappelijk orgaan"

end Wetgeving.Gemeentewet
