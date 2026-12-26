import Wetgeving.Rijk.Gemeentewet.H04c.Ombudsman
import Wetgeving.Rijk.Waterschapswet.H06a.Rekenkamer

/-!
# Waterschapswet, hoofdstuk VIA: de ombudsman (art. 51b–51l)

Bron: BWBR0005108, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0005108/2026-01-01>

Ontslag, non-activiteit, personeel en vergoeding (art. 51c lid 1, 3 en 4, 51f lid 1 en 4 en 51h) staan naast die van de rekenkamer in `H06a/Rekenkamer.lean`, de eed (51e) in `H04/Vereisten.lean`.
-/

namespace Wetgeving.Waterschapswet

/-- Wie verzoekschriften over het waterschap behandelt (art. 51b lid 1). -/
@[artikel "51b" 1]
inductive Klachtinstantie where
  | eigenOmbudsman | eigenCommissie | gezamenlijkeOmbudsman | gezamenlijkeCommissie
  /-- Doet het algemeen bestuur niets, dan is het de Nationale ombudsman. -/
  | nationaleOmbudsman
  deriving DecidableEq, Repr

vereist WetNationaleOmbudsman art "1a" voor Klachtinstantie omdat "de Nationale ombudsman is bevoegd als er geen eigen ombudsman is"

/-- Welke ombudsman van art. 9:17 Awb dit is; een commissie telt daar ook als ombudsman. -/
@[artikel "51b" 1]
def Klachtinstantie.volgensAwb : Klachtinstantie → Awb.Ombudsman
  | .nationaleOmbudsman => .nationaal
  | .eigenOmbudsman | .eigenCommissie | .gezamenlijkeOmbudsman | .gezamenlijkeCommissie => .decentraal

/-- Alleen zonder eigen voorziening valt het waterschap onder de Nationale ombudsman. -/
theorem Klachtinstantie.alleenZonderEigenNationaal (k : Klachtinstantie) : k.volgensAwb = .nationaal ↔ k = .nationaleOmbudsman := by cases k <;> decide

/-- Art. 51b lid 2 en 3: instellen en beëindigen kan alleen per 1 januari, met verzending aan de Nationale ombudsman vóór 1 juli van het jaar daarvoor. -/
@[artikel "51b" 2, artikel "51b" 3]
def art51b_besluitGeldig (b : Gemeentewet.Ombudsmanbesluit) : Bool := b.per.dag == 1 && b.per.maand == 1 && decide (b.verzondenAanNationaleOmbudsman.nr < Datum.nr ⟨b.per.jaar - 1, 7, 1⟩)

/-- 30 juni is op tijd, 1 juli een jaar te laat. -/
theorem art51b_grenzen : art51b_besluitGeldig ⟨⟨2027, 1, 1⟩, ⟨2026, 6, 30⟩⟩ = true ∧ art51b_besluitGeldig ⟨⟨2027, 1, 1⟩, ⟨2026, 7, 1⟩⟩ = false ∧ art51b_besluitGeldig ⟨⟨2027, 1, 2⟩, ⟨2026, 6, 1⟩⟩ = false ∧
    art51b_besluitGeldig ⟨⟨2027, 2, 1⟩, ⟨2026, 6, 1⟩⟩ = false := by decide +kernel

/-- Art. 51c lid 2 en 51i lid 1 en 3: bij een ombudsman hoort een plaatsvervanger, bij een commissie een voorzitter en een plaatsvervangend voorzitter, uit de leden. -/
@[artikel "51c" 2, artikel "51i" 1, artikel "51i" 3]
def ombudsmanBezet (commissie plaatsvervanger voorzitterUitLeden vicevoorzitterUitLeden : Bool) : Bool := if commissie then voorzitterUitLeden && vicevoorzitterUitLeden else plaatsvervanger

/-- Art. 51d lid 1: geen betrekking die ongewenst is voor een goede vervulling van het ambt, of voor onpartijdigheid, onafhankelijkheid of het vertrouwen daarin. -/
@[artikel "51d" 1]
def art51d_toegestaan (ongewenstVoorAmbt ongewenstVoorOnafhankelijkheid : Bool) : Bool := !(ongewenstVoorAmbt || ongewenstVoorOnafhankelijkheid)

/-- Art. 51f lid 2: de ombudsman krijgt geen instructies, "noch in het algemeen, noch voor een enkel geval". -/
@[artikel "51f" 2]
def art51f_lid2_instructieMogelijk (_algemeen : Bool) : Bool := false

/-- Art. 51f lid 3: zijn personeel werkt niet voor een orgaan waarnaar hij onderzoek kan doen. -/
@[artikel "51f" 3]
def art51f_lid3_toegestaan (ombudsmanKanOrgaanOnderzoeken : Bool) : Bool := !ombudsmanKanOrgaanOnderzoeken

/-- De eisen voor ombudsman en commissie, en zijn onafhankelijkheid. -/
theorem ombudsman_eisen (p v w a b : Bool) : ombudsmanBezet false p v w = p ∧ ombudsmanBezet true p v w = (v && w) ∧ art51d_toegestaan a b = (!a && !b) ∧ art51f_lid2_instructieMogelijk a = false ∧ art51f_lid3_toegestaan b = !b := by
  cases p <;> cases v <;> cases w <;> cases a <;> cases b <;> decide

/-- Art. 51g, 51j lid 1 en 51k lid 2: aan wie het jaarverslag gaat: het algemeen bestuur (`raad`), of bij een gezamenlijke instantie de vertegenwoordigende organen van alle deelnemers. -/
@[artikel "51g", artikel "51j" 1, artikel "51k" 2]
def Klachtinstantie.verslagAan : Klachtinstantie → Gemeentewet.Verslagontvanger
  | .eigenOmbudsman | .eigenCommissie => .raad
  | .gezamenlijkeOmbudsman | .gezamenlijkeCommissie => .vertegenwoordigendeOrganenDeelnemers
  | .nationaleOmbudsman => .nietGeregeld

/-- Welke artikelen over de ombudsman gelden voor een lid van een eigen commissie (art. 51j lid 2) en van een gezamenlijke instantie (art. 51k lid 3). -/
@[artikel "51j" 2, artikel "51k" 3]
def overeenkomstig (gezamenlijk : Bool) : List String := if gezamenlijk then ["51c", "51d", "51e", "51f", "51h", "51i"] else ["51c lid 3", "51c lid 4", "51d", "51e", "51f", "51h"]

/-- **Alleen benoeming, plaatsvervanger en jaarverslag zijn voor een commissie apart geregeld**; een gezamenlijke instantie mist alleen art. 51g. -/
theorem overeenkomstig_zonderVerslag : ["51c lid 1", "51c lid 2", "51c lid 3", "51c lid 4", "51d", "51e", "51f", "51g", "51h", "51i"].filter (!(overeenkomstig false).contains ·) = ["51c lid 1", "51c lid 2", "51g", "51i"] ∧
    ["51c", "51d", "51e", "51f", "51g", "51h", "51i"].filter (!(overeenkomstig true).contains ·) = ["51g"] ∧ [Klachtinstantie.eigenOmbudsman, .eigenCommissie, .gezamenlijkeOmbudsman, .gezamenlijkeCommissie, .nationaleOmbudsman].map (·.verslagAan) =
      [.raad, .raad, .vertegenwoordigendeOrganenDeelnemers, .vertegenwoordigendeOrganenDeelnemers, .nietGeregeld] := by decide

/-- Met wie het algemeen bestuur een gezamenlijke ombudsman kan instellen (art. 51k lid 1). De tekst zegt "andere gemeenten" en "een of meer waterschappen": overgenomen uit de Gemeentewet. -/
@[artikel "51k" 1]
def art51k_deelnemer : Gemeentewet.Ombudsmandeelnemer → Bool
  | .gemeente | .provincie | .waterschap | .openbaarLichaam | .gemeenschappelijkOrgaan => true

/-- Eén deelnemer van deze soort als partner in een gemeenschappelijke rekenkamer; `none`: art. 51al noemt hem niet. -/
@[artikel "51al", artikel "51k" 1]
def alsRekenkamer : Gemeentewet.Ombudsmandeelnemer → Option Rekenkamerdeelnemers
  | .waterschap => some ⟨1, 0, 0⟩
  | .provincie => some ⟨0, 1, 0⟩
  | .gemeente => some ⟨0, 0, 1⟩
  | .openbaarLichaam | .gemeenschappelijkOrgaan => none

/-- **Een ombudsman delen kan met meer partijen dan een rekenkamer delen**: ook met een samenwerkingsverband. -/
theorem ombudsman_ruimerDanRekenkamer (d : Gemeentewet.Ombudsmandeelnemer) : art51k_deelnemer d = true ∧ ((alsRekenkamer d).any (·.mogelijk) = true ↔ d ≠ .openbaarLichaam ∧ d ≠ .gemeenschappelijkOrgaan) ∧
    ([.waterschap, .provincie, .gemeente] : List Gemeentewet.Ombudsmandeelnemer).map (fun x => (alsRekenkamer x).bind (·.alsRegeling.hoofdstuk)) = [some .waterschappen, some .provinciesWaterschappen, some .gemeentenWaterschappen] ∧
    (alsRekenkamer d).all (fun r => r.waterschappen + r.provincies + r.gemeenten == 1) = true := by cases d <;> decide

/-- Art. 51l: de regels over gemeenschappelijke organen gelden alleen voor zover de aard van de taak zich niet verzet. -/
@[artikel "51l"]
def art51l_wgrGeldt (aardVanTaakVerzetZich : Bool) : Bool := !aardVanTaakVerzetZich

/-- Ook bij een gemeenschappelijke regeling kan niemand de ombudsman dus instructies geven als zijn taak zich daartegen verzet. -/
theorem art51l_onafhankelijk (a : Bool) : art51l_wgrGeldt true = false ∧ art51l_wgrGeldt false = true ∧ (art51l_wgrGeldt true && !art51f_lid2_instructieMogelijk a) = false := by cases a <;> decide

end Wetgeving.Waterschapswet
