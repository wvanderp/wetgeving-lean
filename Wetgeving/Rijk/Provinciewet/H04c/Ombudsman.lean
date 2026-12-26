import Wetgeving.Rijk.Gemeentewet.H04c.Ombudsman
import Wetgeving.Rijk.Provinciewet.H04a.Rekenkamer

/-!
# Provinciewet, hoofdstuk IVC: de ombudsman (art. 79q–79aa)

Bron: BWBR0005645, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0005645/2026-07-01>

Ontslag en non-activiteit (art. 79r lid 3 en 4) staan naast die van de rekenkamer in `H04a/Rekenkamer.lean`, de eed (79t) in `H02/Samenstelling.lean`. Art. 79p is vervallen.
-/

namespace Wetgeving.Provinciewet

/-- Wie verzoekschriften over de provincie behandelt (art. 79q lid 1). -/
@[artikel "79q" 1]
inductive Klachtinstantie where
  | provincialeOmbudsman | provincialeCommissie | gezamenlijkeOmbudsman | gezamenlijkeCommissie
  /-- Doen provinciale staten niets, dan is het de Nationale ombudsman. -/
  | nationaleOmbudsman
  deriving DecidableEq, Repr

vereist WetNationaleOmbudsman art "1a" voor Klachtinstantie omdat "de Nationale ombudsman is bevoegd als er geen eigen ombudsman is"

/-- Welke ombudsman van art. 9:17 Awb dit is; een commissie telt daar ook als ombudsman. -/
@[artikel "79q" 1]
def Klachtinstantie.volgensAwb : Klachtinstantie → Awb.Ombudsman
  | .nationaleOmbudsman => .nationaal
  | .provincialeOmbudsman | .provincialeCommissie | .gezamenlijkeOmbudsman | .gezamenlijkeCommissie => .decentraal

/-- Alleen zonder eigen voorziening valt de provincie onder de Nationale ombudsman. -/
theorem Klachtinstantie.alleenZonderEigenNationaal (k : Klachtinstantie) : k.volgensAwb = .nationaal ↔ k = .nationaleOmbudsman := by cases k <;> decide

/-- Art. 79q lid 2 en 3: instellen en beëindigen kan alleen per 1 januari, met verzending aan de Nationale ombudsman vóór 1 juli van het jaar daarvoor. -/
@[artikel "79q" 2, artikel "79q" 3]
def art79q_besluitGeldig (b : Gemeentewet.Ombudsmanbesluit) : Bool :=
  b.per.dag == 1 && b.per.maand == 1 && decide (b.verzondenAanNationaleOmbudsman.nr < Datum.nr ⟨b.per.jaar - 1, 7, 1⟩)

/-- Art. 79r lid 2 en 79x lid 1 en 3: bij een ombudsman hoort een plaatsvervanger, bij een commissie een voorzitter en een plaatsvervangend voorzitter, uit de leden. -/
@[artikel "79r" 2, artikel "79x" 1, artikel "79x" 3]
def ombudsmanBezet (commissie plaatsvervanger voorzitterUitLeden vicevoorzitterUitLeden : Bool) : Bool :=
  (commissie || plaatsvervanger) && (!commissie || (voorzitterUitLeden && vicevoorzitterUitLeden))

/-- Art. 79s lid 1: geen betrekking die ongewenst is voor een goede vervulling van het ambt, of voor onpartijdigheid, onafhankelijkheid of het vertrouwen daarin. -/
@[artikel "79s" 1]
def art79s_toegestaan (ongewenstVoorAmbt ongewenstVoorOnafhankelijkheid : Bool) : Bool := !(ongewenstVoorAmbt || ongewenstVoorOnafhankelijkheid)

/-- Art. 79u lid 1: gedeputeerde staten nemen het personeel aan, op voordracht van de ombudsman. Een griffie-uitzondering zoals art. 79j lid 2 is er niet. -/
@[artikel "79u" 1]
def art79u_lid1_geldig (door : Orgaan) (opVoordracht : Bool) : Bool := door == .gedeputeerdeStaten && opVoordracht

/-- Art. 79u lid 2: de ombudsman krijgt geen instructies, "noch in het algemeen, noch voor een enkel geval". -/
@[artikel "79u" 2]
def art79u_lid2_instructieMogelijk (_algemeen : Bool) : Bool := false

/-- Art. 79u lid 3: zijn personeel werkt niet voor een orgaan waarnaar hij onderzoek kan doen. -/
@[artikel "79u" 3]
def art79u_lid3_toegestaan (ombudsmanKanOrgaanOnderzoeken : Bool) : Bool := !ombudsmanKanOrgaanOnderzoeken

/-- **De ombudsman kiest zijn eigen mensen, en niemand kan hem iets opdragen**, ook provinciale staten niet, die hem benoemen. -/
theorem ombudsman_onafhankelijk (o : Orgaan) (v a : Bool) : (art79u_lid1_geldig o v = true ↔ o = .gedeputeerdeStaten ∧ v = true) ∧ art79u_lid2_instructieMogelijk a = false := by
  cases o <;> cases v <;> decide +revert

/-- Art. 79v, 79y lid 1 en 79z lid 2: aan wie het jaarverslag gaat: provinciale staten, of bij een gezamenlijke instantie de vertegenwoordigende organen van alle deelnemers. -/
@[artikel "79v", artikel "79y" 1, artikel "79z" 2]
def Klachtinstantie.verslagAan : Klachtinstantie → Gemeentewet.Verslagontvanger
  | .provincialeOmbudsman | .provincialeCommissie => .raad
  | .gezamenlijkeOmbudsman | .gezamenlijkeCommissie => .vertegenwoordigendeOrganenDeelnemers
  | .nationaleOmbudsman => .nietGeregeld

/-- Welke artikelen over de ombudsman voor een lid van een provinciale commissie (art. 79y lid 2) en van een gezamenlijke instantie (art. 79z lid 3) gelden. -/
@[artikel "79y" 2, artikel "79z" 3]
def overeenkomstig (gezamenlijk : Bool) : List String := if gezamenlijk then ["79r", "79s", "79t", "79u", "79w", "79x"] else ["79r lid 3", "79r lid 4", "79s", "79t", "79u", "79w"]

/-- **Voor een lid van een ombudscommissie geldt bijna alles wat voor de ombudsman geldt**: alleen de benoeming (79r lid 1), de plaatsvervanger (lid 2) en het jaarverslag (79v) zijn voor de commissie apart geregeld. Een gezamenlijke instantie
mist alleen art. 79v, en krijgt de regels over een commissie (79x) erbij. -/
theorem overeenkomstig_zonderVerslag : ["79r lid 1", "79r lid 2", "79r lid 3", "79r lid 4", "79s", "79t", "79u", "79v", "79w", "79x"].filter (!(overeenkomstig false).contains ·) = ["79r lid 1", "79r lid 2", "79v", "79x"] ∧
    ["79r", "79s", "79t", "79u", "79v", "79w", "79x"].filter (!(overeenkomstig true).contains ·) = ["79v"] ∧ Klachtinstantie.gezamenlijkeCommissie.verslagAan ≠ Klachtinstantie.provincialeCommissie.verslagAan := by decide

/-- Met wie provinciale staten een gezamenlijke ombudsman kunnen instellen (art. 79z lid 1): met iedere soort die de Gemeentewet ook noemt. -/
@[artikel "79z" 1]
def art79z_deelnemer : Gemeentewet.Ombudsmandeelnemer → Bool
  | .provincie | .gemeente | .waterschap | .openbaarLichaam | .gemeenschappelijkOrgaan => true

/-- Eén deelnemer van deze soort als partner van de provincie in een gemeenschappelijke rekenkamer; `none`: art. 79l noemt hem niet. -/
@[artikel "79z" 1, artikel "79l"]
def alsRekenkamer : Gemeentewet.Ombudsmandeelnemer → Option Rekenkamerdeelnemers
  | .provincie => some ⟨1, 0, 0⟩
  | .gemeente => some ⟨0, 1, 0⟩
  | .waterschap => some ⟨0, 0, 1⟩
  | .openbaarLichaam | .gemeenschappelijkOrgaan => none

/-- **Een ombudsman delen kan met meer partijen dan een rekenkamer delen**: ook met een samenwerkingsverband. -/
theorem ombudsman_ruimerDanRekenkamer (d : Gemeentewet.Ombudsmandeelnemer) : art79z_deelnemer d = true ∧ ((alsRekenkamer d).any (·.mogelijk) = true ↔ d ≠ .openbaarLichaam ∧ d ≠ .gemeenschappelijkOrgaan) := by
  cases d <;> decide

/-- Art. 79aa: de regels over gemeenschappelijke organen gelden alleen voor zover de aard van de taak zich niet verzet. -/
@[artikel "79aa"]
def art79aa_wgrGeldt (aardVanTaakVerzetZich : Bool) : Bool := !aardVanTaakVerzetZich

end Wetgeving.Provinciewet
