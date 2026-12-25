import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H02.Taken
import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H07.Klachten

/-!
# Wiv 2017, § 7.2.4: meldingen van een vermoeden van een misstand (art. 125–131)

Bron: zie `H01/Begrippen.lean`. Wie de melding behandelt (art. 127 lid 1, 116 en 118) staat in `Klachten.lean`.
-/

namespace Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017

/-- Art. 125 onder c: het maatschappelijk belang dat in het geding is. -/
@[artikel "125"]
inductive Maatschappelijkbelang where
  | wettelijkVoorschriftGeschonden | gevaarVoorPersonen | gevaarFunctionerenOpenbareDienst
  deriving DecidableEq, Repr

/-- Een melding (art. 125 en 126). -/
@[artikel "125", artikel "126"]
structure Melding where
  /-- Art. 125 onder a: betrokken (geweest) bij de uitvoering van deze wet of de Wet veiligheidsonderzoeken. -/
  betrokkenGeweest : Bool
  /-- Art. 125 onder c: redelijke gronden, uit eigen kennis van de dienst of uit die betrokkenheid. -/
  redelijkeGronden : Bool
  belang : Option Maatschappelijkbelang
  /-- Art. 126 lid 1: intern gemeld, en niet binnen een redelijke termijn of niet naar behoren behandeld. -/
  internTevergeefs : Bool
  /-- Art. 126 lid 2: intern melden kan redelijkerwijs niet worden gevraagd. -/
  internNietTeVragen : Bool := false
  /-- Art. 126 lid 3 en 4: naam en adres, de organisaties, de misstand, de reden en de gegevens waarover de melder
  redelijkerwijs kan beschikken. -/
  volledig : Bool
  deriving DecidableEq, Repr

/-- Art. 125, 126 lid 1–5 en 127 lid 1: is dit een melding waarvoor de weg naar de klachtafdeling openstaat? -/
@[artikel "125", artikel "126" 1, artikel "126" 2, artikel "126" 5, artikel "127" 1]
def Melding.ontvankelijk (m : Melding) : Bool :=
  m.betrokkenGeweest && m.redelijkeGronden && m.belang.isSome && (m.internTevergeefs || m.internNietTeVragen)

/-- **Eerst intern, tenzij dat niet te vragen is.** Een buitenstaander kan geen misstand melden; voor hem is er alleen de
klacht. -/
theorem art126_eerstIntern (m : Melding) (h : m.ontvankelijk = true) :
    (m.internTevergeefs = true ∨ m.internNietTeVragen = true) ∧ m.betrokkenGeweest = true := by simp_all [Melding.ontvankelijk]

/-- Redenen om niet (verder) te onderzoeken (art. 128). -/
@[artikel "126" 3, artikel "126" 4, artikel "128" 1, artikel "128" 2]
inductive Meldingsgrond where
  | onvolledig                                      -- lid 1 onder a
  | kennelijkOngegrond                              -- b
  | onvoldoendeBelang                               -- c
  /-- d: al in behandeling, of afgedaan zonder nieuw feit. -/
  | herhaling (inBehandeling nieuwFeit : Bool)
  | onherroepelijkGeoordeeld                        -- e
  | melderWerktNietMee                              -- f
  /-- Lid 2: er loopt een strafzaak over de gedraging. -/
  | strafzaakLoopt
  deriving DecidableEq, Repr

/-- Art. 128 en 129: wat de afdeling met de melding doet. Een lopende strafzaak verbiedt onderzoek; de andere gronden laten
haar vrij. -/
@[artikel "128" 1, artikel "128" 2]
def meldingsplicht (m : Melding) (gronden : List Meldingsgrond) : Awb.Onderzoeksplicht :=
  if !m.ontvankelijk || gronden.contains .strafzaakLoopt then .onbevoegd
  else if !m.volledig || gronden.any (fun g => match g with | .herhaling b n => b || !n | _ => true) then .vrij
  else .verplicht

/-- Strafvervolging legt het onderzoek stil. Een onherroepelijk vonnis niet: dan mag de afdeling nog, al hoeft zij niet. -/
theorem art128_strafzaak (m : Melding) (h : m.ontvankelijk = true) :
    meldingsplicht m [.strafzaakLoopt] = .onbevoegd ∧ meldingsplicht m [.onherroepelijkGeoordeeld] = .vrij := by
  constructor <;> simp [meldingsplicht, h]

/-- Art. 127 lid 2 en 129: wat de minister over de melding hoort. -/
@[artikel "127" 2, artikel "129"]
structure Ministerbericht where
  inhoud : Bool
  herleidbaarTotMelder : Bool
  melderStemtIn : Bool
  /-- Art. 129: gestopt of niet begonnen; de minister hoort dat alleen als hij de melding al kende. -/
  beeindigingGemeld : Bool := false
  deriving DecidableEq, Repr

@[artikel "127" 2, artikel "129"]
def Ministerbericht.inOrde (b : Ministerbericht) : Bool :=
  (!b.herleidbaarTotMelder || b.melderStemtIn) && (!b.beeindigingGemeld || b.inhoud)

/-- **De minister weet nooit wie meldde, tenzij de melder het goedvindt.** -/
theorem art127_melderBeschermd (b : Ministerbericht) (h : b.inOrde = true) (hs : b.melderStemtIn = false)
    : b.herleidbaarTotMelder = false := by
  cases hr : b.herleidbaarTotMelder <;> simp_all [Ministerbericht.inOrde]

/-- Afronding van een onderzoek (art. 131). -/
@[artikel "131"]
structure Misstandrapport where
  /-- Lid 3 en 4: minister en melder konden op het ontwerp reageren. -/
  ministerKonReageren : Bool
  melderKonReageren : Bool
  /-- Lid 5 en 6: het oordeel is schriftelijk aan melder en minister meegedeeld; de redenen aan de melder tenzij het
  staatsbelang zich verzet. -/
  oordeelMeegedeeld : Bool
  /-- Lid 7: de minister zegt binnen twee weken wat hij doet. -/
  oordeelOntvangen : Dag
  reactieMinister : Dag
  /-- Lid 8: zo spoedig mogelijk naar een of beide Kamers. -/
  naarKamer : Bool
  afgeschermdInKamerstuk : List Afgeschermd := []
  deriving DecidableEq, Repr

@[artikel "131" 1, artikel "131" 2, artikel "131" 3, artikel "131" 4, artikel "131" 5, artikel "131" 6, artikel "131" 7,
  artikel "131" 8]
def Misstandrapport.inOrde (r : Misstandrapport) : Bool :=
  r.ministerKonReageren && r.melderKonReageren && r.oordeelMeegedeeld &&
    decide (r.reactieMinister ≤ r.oordeelOntvangen + weken 2) && r.naarKamer &&
    r.afgeschermdInKamerstuk.all fun g => art12_magMeedelen (some g) .openbaar

/-- Het oordeel over een misstand gaat altijd naar de Kamer, dat over een klacht niet; maar alleen het oordeel over een
klacht bindt de minister. -/
theorem misstand_tegenoverKlacht (r : Misstandrapport) (h : r.inOrde = true) :
    r.naarKamer = true ∧ Controletaak.misstanden.bindend = false ∧ Controletaak.klachten.bindend = true := by
  simp only [Misstandrapport.inOrde, Bool.and_eq_true] at h
  exact ⟨h.1.2, rfl, rfl⟩

/-- Art. 131 lid 9: wat een oordeel of aanbeveling niet vaststelt. -/
@[artikel "131" 9]
inductive Rechtsgevolg where
  | civieleAansprakelijkheid | vermoedenVanSchuld | misstandAannemelijk
  deriving DecidableEq, Repr

@[artikel "131" 1, artikel "131" 9]
def Rechtsgevolg.volgtUitOordeel (g : Rechtsgevolg) : Bool := g == .misstandAannemelijk

theorem art131_lid9 (g : Rechtsgevolg) : g.volgtUitOordeel = true ↔ g = .misstandAannemelijk := by cases g <;> decide

end Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017
