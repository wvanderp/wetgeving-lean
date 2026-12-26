import Wetgeving.Rijk.BesluitActiviteitenLeefomgeving.H06.Rijkswateren
import Wetgeving.Rijk.BesluitActiviteitenLeefomgeving.H08.Rijkswegen
import Wetgeving.Rijk.InvoeringswetOmgevingswet.H04.LopendeAanvragen

/-!
# Invoeringsbesluit Omgevingswet, art. 8.1.11–8.1.13: hoe lang een vergunning van rechtswege geldt

Bron: BWBR0044923, toestand van 1 oktober 2026.

Wie op 1 januari 2024 opeens een omgevingsvergunning nodig had voor wat hij al deed, kreeg er een van rechtswege, voor twee jaar (art. 4.14
Invoeringswet Omgevingswet). Dit besluit geeft voor werken bij rijkswateren en rijkswegen een andere termijn.

* Art. 8.1.11 geldt sinds 1 januari 2025 (Stb. 2024, 330).
* Art. 8.1.12 en 8.1.13 gelden sinds 1 oktober 2026 (Stb. 2026, 164 en 297). Stb. 2026, 164 liet toe dat zij zouden terugwerken tot 1 januari 2026.
  Het inwerkingtredingsbesluit bepaalt dat niet.
-/

namespace Wetgeving.InvoeringsbesluitOmgevingswet

open Wetgeving.BesluitActiviteitenLeefomgeving (Art6_1_Feiten Art8_1_Feiten art6_17_vergunningplicht art8_16_vergunningplicht)
open Wetgeving.InvoeringswetOmgevingswet (Geldigheidsduur NieuwVergunningplichtig art4_14_gewoneTermijn art4_14_vergunning)

/-- Art. 8.1.11: wat de waterbeheerder zonder termijn mag voortzetten, met de bepaling uit het Besluit activiteiten leefomgeving die de vergunning
eist. -/
@[artikel "8.1.11"]
inductive Instandhouding where
  /-- a: verharding, houtbeplanting, oeverwerk, steiger, kabel of leiding bij een rijkswater dat geen kanaal is (art. 6.17 lid 1). -/
  | bijRijkswater
  /-- b: bouwwerken, werken en objecten bij een kanaal (art. 6.17 lid 2). -/
  | bijKanaal
  /-- c: hetzelfde bij een waterkering (art. 6.18). -/
  | bijWaterkering
  /-- d: een terreinophoging van meer dan 50 m³ per perceel, ook het aanleggen (art. 6.29). -/
  | terreinophoging
  /-- e: materieel en materialen bij een rijkswater laten staan of liggen tussen 1 oktober en 1 april (art. 6.58). -/
  | materieelBijRijkswater
  /-- f: hetzelfde bij een waterkering, het hele jaar (art. 6.59). -/
  | materieelBijWaterkering
  /-- g: werken in de Noordzee, buiten de strook tussen duinvoet en laagwaterlijn (art. 7.17 lid 1). -/
  | inNoordzee
  /-- h: werken in die strook (art. 7.17 lid 2). -/
  | opStrand
  /-- i: bodemophoging of landaanwinning in de Noordzee (art. 7.28 lid 1). -/
  | landaanwinning
  /-- j: een zandbanket in stand houden en zand verplaatsen op het strand (art. 7.28 lid 2). -/
  | zandOpStrand
  deriving DecidableEq, Repr

/-- Art. 8.1.12: waarvoor de vergunning van de waterbeheerder vier jaar geldt. -/
@[artikel "8.1.12"]
inductive Watervoorziening where
  /-- a: instroomvoorziening bij een rijkswater (art. 6.35). -/
  | instroom
  /-- b: water of grondwater onttrekken (art. 6.36). -/
  | onttrekken
  /-- c: uitstroomvoorziening bij een rijkswater (art. 6.54). -/
  | uitstroom
  /-- d: water lozen door een uitstroomvoorziening (art. 6.55 lid 1 onder c). -/
  | lozen
  /-- e: uitstroomvoorziening in de Noordzee (art. 7.59). -/
  | uitstroomNoordzee
  /-- f: water lozen door een uitstroomvoorziening in de Noordzee (art. 7.60 lid 1 onder c). -/
  | lozenNoordzee
  deriving DecidableEq, Repr

/-- Waarvoor de vergunning van rechtswege geldt. -/
inductive Activiteitsoort where
  /-- Art. 8.1.11, alleen door of namens de waterbeheerder. -/
  | instandhouding (i : Instandhouding)
  /-- Art. 8.1.12, alleen door of namens de waterbeheerder. -/
  | watervoorziening (w : Watervoorziening)
  /-- Art. 8.1.13: iets bij een rijksweg (art. 8.16 Besluit activiteiten leefomgeving), door wie dan ook. -/
  | bijRijksweg
  | andere
  deriving DecidableEq, Repr

/-- De termijn die dit besluit nu noemt; anders de twee jaar van art. 4.14. -/
@[artikel "8.1.11", artikel "8.1.12", artikel "8.1.13"]
def termijn : Activiteitsoort → Geldigheidsduur
  | .instandhouding _ => .onbeperkt
  | .watervoorziening _ => .jaren 4
  | .bijRijksweg => .jaren 5
  | .andere => art4_14_gewoneTermijn

/-- De dag waarop het artikel met die termijn in werking trad. -/
def termijnSinds : Activiteitsoort → Dag
  | .instandhouding _ => Datum.nr ⟨2025, 1, 1⟩
  | .watervoorziening _ | .bijRijksweg => Datum.nr ⟨2026, 10, 1⟩
  | .andere => InvoeringswetOmgevingswet.inwerkingtreding

/-- De termijn volgens het recht van dag `nu`. -/
def termijnOp (s : Activiteitsoort) (nu : Dag) : Geldigheidsduur := if termijnSinds s ≤ nu then termijn s else art4_14_gewoneTermijn

/-- Heeft iemand op dag `nu` voor deze activiteit een vergunning van rechtswege? -/
def vergunningVanRechtswege (a : NieuwVergunningplichtig) (s : Activiteitsoort) (nu : Dag) : Bool :=
  art4_14_vergunning a (termijnOp s nu) nu

/-- **Van 1 januari tot 1 oktober 2026 was er geen vergunning.** De verlenging van art. 8.1.12 en 8.1.13 kwam negen maanden nadat de twee jaar om
waren, en werkt niet terug. -/
theorem verlenging_gat (a : NieuwVergunningplichtig) (s : Activiteitsoort) (h : s = .bijRijksweg ∨ ∃ w, s = .watervoorziening w) (nu : Dag)
    (h₁ : Datum.nr ⟨2026, 1, 1⟩ ≤ nu) (h₂ : nu < Datum.nr ⟨2026, 10, 1⟩) : vergunningVanRechtswege a s nu = false := by
  have ht : termijnOp s nu = art4_14_gewoneTermijn := by
    rcases h with rfl | ⟨w, rfl⟩ <;> simp [termijnOp, termijnSinds, Nat.not_le.2 h₂]
  have he : Kalender.jarenLater InvoeringswetOmgevingswet.inwerkingtreding 2 = Datum.nr ⟨2026, 1, 1⟩ := by decide +kernel
  simp [vergunningVanRechtswege, ht, art4_14_vergunning, art4_14_gewoneTermijn, Geldigheidsduur.loopt, he, Nat.not_lt.2 h₁]

/-- De laatste dag: 31 december 2027 voor watervoorzieningen en 31 december 2028 bij een rijksweg. Instandhouding door de waterbeheerder kent er
geen. -/
theorem verlenging_laatsteDag (w : Watervoorziening) (i : Instandhouding) :
    let a : NieuwVergunningplichtig := ⟨true, true, true⟩
    vergunningVanRechtswege a (.watervoorziening w) (Datum.nr ⟨2027, 12, 31⟩) = true ∧
    vergunningVanRechtswege a (.watervoorziening w) (Datum.nr ⟨2028, 1, 1⟩) = false ∧
    vergunningVanRechtswege a .bijRijksweg (Datum.nr ⟨2028, 12, 31⟩) = true ∧
    vergunningVanRechtswege a .bijRijksweg (Datum.nr ⟨2029, 1, 1⟩) = false ∧
    vergunningVanRechtswege a (.instandhouding i) (Datum.nr ⟨2100, 1, 1⟩) = true := by
  cases w <;> cases i <;> decide +kernel

/-- Bij een rijksweg: is de activiteit op dag `nu` verboden omdat de vergunning ontbreekt? `verleend`: er is intussen een gewone vergunning
verleend. -/
def rijksweg_zonderVergunning (f : Art8_1_Feiten) (a : NieuwVergunningplichtig) (verleend : Bool) (nu : Dag) : Bool :=
  art8_16_vergunningplicht f && !verleend && !vergunningVanRechtswege a .bijRijksweg nu

/-- **De reclamemast langs de rijksweg.** Zij stond er al voor 2024, kwam toen binnen het beperkingengebied te liggen en is niet veranderd. Zonder
aanvraag was zij in de zomer van 2026 verboden, en is zij dat sinds 1 oktober 2026 niet meer. -/
theorem rijksweg_reclamemast :
    let mast : Art8_1_Feiten := { beheerRijk := true, binnenBeperkingengebied := true, activiteit := .bouwwerkWerkOfObject false }
    let a : NieuwVergunningplichtig := ⟨true, true, true⟩
    [(⟨2025, 12, 31⟩ : Datum), ⟨2026, 7, 1⟩, ⟨2026, 10, 1⟩].map (fun d => rijksweg_zonderVergunning mast a false d.nr) = [false, true, false] := by
  decide +kernel

/-- Wat art. 8.1.11 onder b, c, e en f noemt, is volgens het Besluit activiteiten leefomgeving echt vergunningplichtig, tenzij het onderhoud of herstel
is. Onder e geldt dat alleen in de winter. -/
theorem instandhouding_vergunningplichtig (m : Nat) :
    let f : Art6_1_Feiten := { beheerRijk := true, binnenBeperkingengebied := true, werk := .kanaal, activiteit := .bouwwerk m }
    art6_17_vergunningplicht f = true ∧ art6_17_vergunningplicht { f with werk := .waterkering } = true ∧
    art6_17_vergunningplicht { f with werk := .oppervlaktewaterGeenKanaal, activiteit := .materieel true } = true ∧
    art6_17_vergunningplicht { f with werk := .oppervlaktewaterGeenKanaal, activiteit := .materieel false } = false ∧
    art6_17_vergunningplicht { f with werk := .waterkering, activiteit := .materieel false } = true ∧
    art6_17_vergunningplicht { f with onderhoudDoorBeheerder := true } = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Wetgeving.InvoeringsbesluitOmgevingswet
