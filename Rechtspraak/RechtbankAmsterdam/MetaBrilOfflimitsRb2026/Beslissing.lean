import Basis.Kalender
import Rechtspraak.RechtbankAmsterdam.MetaBrilOfflimitsRb2026.Kader
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek2.Dwangsom

/-!
# Rb. Amsterdam 24 december 2026: de Meta-bril mag niet meer worden aangeboden

Bron: [ECLI:NL:RBAMS:2026:12601](https://uitspraken.rechtspraak.nl/details?id=ECLI:NL:RBAMS:2026:12601), kort geding van twee stichtingen tegen vier bedrijven van Meta en tegen Luxottica.
-/

namespace Rechtspraak.MetaBrilOfflimitsRb2026

open Wetgeving

/-! ## Mogen de stichtingen dit vragen? -/

/-- De stichtingen onder het lichte regime (rov. 4.12–4.18). Wat het vonnis niet vaststelt, is invoer: toezicht, inspraak, middelen en ervaring. -/
@[overweging "4.12", overweging "4.15", overweging "4.16", overweging "4.17", overweging "4.18"]
def stichting (toezicht inspraak middelen ervaring : Bool) : BurgerlijkWetboek.Eiserorganisatie where
  waarborgen := { toezicht, inspraak, middelen, ervaring, pagina := [] }
  rechtssfeer := { merendeelHierAannemelijk := true }
  overleg := { voldoendeGetracht := true }
  jaarstukken := { jaarrekening := false, bestuursverslag := false }
  lichteGrond := { aardVordering := true }

/-- **De stichtingen zijn ontvankelijk, ook zonder bewijs van toezicht, geld of ervaring**, omdat zij geen schadevergoeding vragen. Dat zij geen opdracht hebben van wie is gefilmd, staat ook onder de AVG niet in de weg. Hadden zij
wel geld gevraagd, dan viel het lichte regime weg. -/
theorem stichting_ontvankelijk (t i m e : Bool) : (stichting t i m e).ontvankelijk = true ∧ { stichting t i m e with vordertSchadevergoedingInGeld := true }.ontvankelijk = false ∧
    ({} : AVG.Belangenorganisatie).mag .klachtOfVordering false true = true := by
  cases t <;> cases i <;> cases m <;> cases e <;> decide

/-! ## De bril aanbieden -/

/-- Wat de voorzieningenrechter over het aanbieden vaststelt. -/
@[overweging "4.23", overweging "4.26", overweging "4.33", overweging "4.34", overweging "4.35", overweging "4.37", overweging "4.38", overweging "4.39", overweging "4.41", overweging "4.43"]
def vaststellingen : Vaststellingen where
  spoedeisend := some true               -- 4.23
  eigenInbreuk := some false             -- 4.26
  inmengingVoorzienbaar := some true     -- 4.33
  effectieveWaarborgen := some false     -- 4.31, 4.37–4.39
  gevolgVanOntwerp := some true          -- 4.41
  rechtvaardiging := some false          -- 4.36, 4.43

/-- **De motivering draagt het verbod.** -/
theorem verbod_gedragen : draagkracht vaststellingen.aanvullingen (aanbiedverbod true) = .draagt := by decide

/-- **Het verbod staat of valt met vier oordelen.** Had de rechter niets gezegd over wat te voorzien is, over de waarborgen (het lampje en de waarschuwingen), over het ontwerp of over een rechtvaardiging, dan was de motivering onvolledig. Dat Meta zelf geen inbreuk maakt,
is voor de uitkomst niet nodig. -/
theorem verbod_nodig : draagkracht ({ vaststellingen with inmengingVoorzienbaar := none }).aanvullingen (aanbiedverbod true) = .onvolledig ∧
    draagkracht ({ vaststellingen with effectieveWaarborgen := none }).aanvullingen (aanbiedverbod true) = .onvolledig ∧
    draagkracht ({ vaststellingen with gevolgVanOntwerp := none }).aanvullingen (aanbiedverbod true) = .onvolledig ∧
    draagkracht ({ vaststellingen with rechtvaardiging := none }).aanvullingen (aanbiedverbod true) = .onvolledig ∧
    draagkracht ({ vaststellingen with eigenInbreuk := none }).aanvullingen (aanbiedverbod true) = .draagt := by decide

/-- De gedaagden. -/
inductive Gedaagde where
  | metaInc | mptLlc | mptLtd | metaIerland | luxottica
  deriving DecidableEq, Repr

/-- Rov. 4.46 en 4.72: van wie staat vast dat hij de bril in Nederland aanbiedt? Volgens Meta zelf alleen MPT Ltd. Tegen Luxottica is onvoldoende aangevoerd. -/
@[overweging "4.46", overweging "4.72"]
def Gedaagde.biedtAan (g : Gedaagde) : Bool := g == .mptLtd

/-- Rov. 5.1: wie mag de bril niet meer aanbieden? -/
@[overweging "5.1", overweging "5.11"]
def Gedaagde.verboden (g : Gedaagde) (o : Oordelen) : Bool := g.biedtAan && aanbiedverbod true o

/-- **Het verbod treft één bedrijf.** Een ander bedrijf van Meta, Luxottica of een winkel is er zelf niet aan gebonden; MPT Ltd mag de bril wel ook niet via hen laten aanbieden. Wie al een bril heeft, mag hem houden en gebruiken: hij is geen partij,
en de eis om oude brillen aan te passen is afgewezen (rov. 4.48). -/
theorem verbod_eenBedrijf (g : Gedaagde) (o : Oordelen) (h : o ∈ vaststellingen.aanvullingen) : g.verboden o = true ↔ g = .mptLtd := by
  have hv := draagkracht_draagt verbod_gedragen o h
  cases g <;> simp [Gedaagde.verboden, Gedaagde.biedtAan, hv]

/-! ## De beelden verwerken -/

/-- Rov. 4.63–4.66: Meta heeft "in het geheel geen verantwoording afgelegd"; over haar eigen identiteit, doelen en grondslag is zij niet transparant. -/
@[overweging "4.63", overweging "4.64", overweging "4.65", overweging "4.66"]
def verantwoording : AVG.Beginselen := { transparant := some false }

/-- **Het verwerkingsverbod volgt, maar alleen voor wat Meta Ierland zelf bepaalt**: de beelden na het uploaden en die voor de AI-assistent. Voor het filmen en uploaden is de drager zelf verantwoordelijk, ook onder de AVG. -/
theorem verwerkingsverbod_waarvoor (p : Proces) : (verwerkingsverbod true true verantwoording p = true ↔ p = .naUpload ∨ p = .aiAssistent) ∧
    verantwoordelijk .gebruiker .opnemen = true ∧ verantwoordelijk .gebruiker .uploaden = true ∧ AVG.art25_voldaan false false = false := by cases p <;> decide

/-! ## De dwangsom -/

/-- Rov. 4.73, 4.74, 5.3 en 5.6: € 100.000 per dag, ten hoogste € 10.000.000, voor elk van de twee bedrijven, na betekening en niet vóór 18 januari 2027. -/
@[overweging "4.73", overweging "4.74", overweging "5.3", overweging "5.6"]
def dwangsom (betekend : Option Dag) : WetboekVanBurgerlijkeRechtsvordering.Dwangsomveroordeling where
  vorm := .perTijdseenheid 100000 (some 10000000)
  betekend
  pasVanaf := some (Datum.nr ⟨2027, 1, 18⟩)

/-- **Het verbod geldt meteen, maar overtreden kost pas vanaf 18 januari geld.** Zonder betekening kost het nooit iets. Gaat een bedrijf gewoon door, dan is het maximum na honderd dagen bereikt, op 27 april 2027; daarna dwingt de dwangsom
niet meer. -/
theorem dwangsom_verloop : let d := dwangsom (some (Datum.nr ⟨2026, 12, 28⟩))
    d.loopt (Datum.nr ⟨2027, 1, 17⟩) = false ∧ d.loopt (Datum.nr ⟨2027, 1, 18⟩) = true ∧ (dwangsom none).loopt (Datum.nr ⟨2027, 1, 18⟩) = false ∧
    Datum.nr ⟨2027, 4, 27⟩ = Datum.nr ⟨2027, 1, 18⟩ + 99 ∧ d.vorm.verbeurd 99 = 9900000 ∧ d.vorm.verbeurd 100 = 10000000 ∧ d.vorm.verbeurd 101 = 10000000 := by
  decide +kernel

end Rechtspraak.MetaBrilOfflimitsRb2026
