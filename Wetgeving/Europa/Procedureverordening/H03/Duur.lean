import Wetgeving.Europa.Procedureverordening.H03.Afdoening
import Wetgeving.Europa.Procedureverordening.H06.Termijnen

/-!
# Procedureverordening, art. 35: hoe lang de behandeling mag duren

Bron: Verordening (EU) 2024/1348, geconsolideerde tekst van 27 februari 2026 (CELEX 02024R1348-20260227).

Dit is de opvolger van art. 31 van de Procedurerichtlijn. Voor Nederland is het ook de opvolger van art. 42 Vreemdelingenwet 2000: dat is op
12 juni 2026 vervallen en de termijn staat sindsdien alleen nog hier.
-/

namespace Wetgeving.Procedureverordening

/-- Wat er onderzocht wordt; daarvan hangt de termijn af. -/
@[artikel "35"]
inductive Behandeling where
  /-- Lid 1, eerste alinea: ontvankelijkheid volgens art. 38 lid 1 onder a–d of lid 2. -/
  | ontvankelijkheid
  /-- Lid 1, tweede alinea: art. 38 lid 1 onder e. -/
  | laatNaTerugkeerbesluit
  /-- Lid 3: de versnelde procedure van art. 42. -/
  | versneld
  /-- Lid 4: de gewone behandeling ten gronde. -/
  | gewoon
  deriving DecidableEq, Repr

/-- Art. 35 lid 1: welke behandeling bij een grond van art. 38 hoort. -/
@[artikel "35" 1]
def NietOntvankelijk.behandeling : NietOntvankelijk → Behandeling
  | .laatNaTerugkeerbesluit => .laatNaTerugkeerbesluit
  | _ => .ontvankelijkheid

/-- Art. 35 lid 3 en 4: versneld of gewoon, zodra het verzoek ten gronde wordt behandeld. -/
@[artikel "35" 3, artikel "35" 4]
def behandelingTenGronde (nietBegeleideMinderjarige : Bool) (gronden : List Versnellingsgrond) : Behandeling :=
  if art42_versneld nietBegeleideMinderjarige gronden then .versneld else .gewoon

/-- Art. 35 lid 1, 3 en 4: de termijn zonder verlenging, gerekend vanaf de indiening. -/
@[artikel "35" 1, artikel "35" 3, artikel "35" 4]
def Behandeling.termijn : Behandeling → Termijn
  | .ontvankelijkheid => .maanden 2
  | .laatNaTerugkeerbesluit => .werkdagen 10
  | .versneld => .maanden 3
  | .gewoon => .maanden 6

/-- Art. 35 lid 2 en 5: met hoeveel maanden ten hoogste kan worden verlengd. Lid 2 noemt alleen de eerste alinea van lid 1, en lid 5 alleen
lid 4. -/
@[artikel "35" 2, artikel "35" 5]
def Behandeling.verlengbaarMet : Behandeling → Nat
  | .ontvankelijkheid => 2
  | .gewoon => 6
  | .laatNaTerugkeerbesluit | .versneld => 0

/-- Art. 35 lid 2 en 5, a–c: waarom kan worden verlengd. -/
@[artikel "35" 2, artikel "35" 5]
structure Verlengingsgrond where
  /-- a: een onevenredig aantal verzoeken in dezelfde periode, waardoor de termijn ondoenlijk is. -/
  onevenredigAantal : Bool := false
  /-- b. -/
  complex : Bool := false
  /-- c: de vertraging komt "duidelijk en uitsluitend" door de verzoeker die zijn verplichtingen niet nakomt. -/
  uitsluitendDoorVerzoeker : Bool := false
  deriving DecidableEq, Repr

@[artikel "35" 2, artikel "35" 5]
def Verlengingsgrond.aanwezig (g : Verlengingsgrond) : Bool := g.onevenredigAantal || g.complex || g.uitsluitendDoorVerzoeker

/-- Art. 35 lid 2 en 5: de verlenging met `maanden` mag. -/
@[artikel "35" 2, artikel "35" 5]
def Behandeling.verlengingToegestaan (b : Behandeling) (g : Verlengingsgrond) (maanden : Nat) : Bool :=
  maanden == 0 || (g.aanwezig && decide (maanden ≤ b.verlengbaarMet))

/-- Art. 35 lid 1–6: de laatste dag. Bij een overdracht uit een andere lidstaat (lid 6) is `indiening` de dag waarop het verzoek hier is
ingediend. -/
@[artikel "35"]
def art35_uiterlijk (b : Behandeling) (indiening : Dag) (verlenging : Nat := 0) : Dag :=
  match b.termijn with
  | .maanden n => (Termijn.maanden (n + verlenging)).laatsteDag indiening
  | t => t.laatsteDag indiening

/-- Art. 35 lid 7: uitstel kan bij de gewone behandeling, als het land van herkomst onzeker is, dat naar verwachting tijdelijk is, en
daardoor geen beslissing op tijd kan worden verwacht. -/
@[artikel "35" 7]
def art35_lid7_uitstelMogelijk (b : Behandeling) (onzekereSituatie tijdelijk geenBeslissingTeVerwachten : Bool) : Bool :=
  b == .gewoon && onzekereSituatie && tijdelijk && geenBeslissingTeVerwachten

/-- Art. 35 lid 7 onder a: om de hoeveel maanden de situatie in het land ten minste opnieuw wordt bekeken. -/
@[artikel "35" 7]
def art35_lid7_heronderzoekMaanden : Nat := 4

/-- Art. 35 lid 7, slot: "in elk geval af binnen 21 maanden na de indiening". -/
@[artikel "35" 7]
def art35_lid7_uiterlijk (indiening : Dag) : Dag := (Termijn.maanden 21).laatsteDag indiening

/-- Een versnelde behandeling en het onderzoek bij een laat verzoek zijn niet te verlengen, om welke reden ook. -/
theorem art35_nietVerlengbaar (b : Behandeling) (hb : b = .versneld ∨ b = .laatNaTerugkeerbesluit) (g : Verlengingsgrond) (n : Nat)
    (h : b.verlengingToegestaan g n = true) : n = 0 := by
  rcases hb with rfl | rfl <;> simp [Behandeling.verlengingToegestaan, Behandeling.verlengbaarMet] at h <;> omega

/-- Zonder een grond van lid 2 of 5 is geen dag verlenging mogelijk. -/
theorem art35_zonderGrond (b : Behandeling) (n : Nat) (h : b.verlengingToegestaan {} n = true) : n = 0 := by
  simpa [Behandeling.verlengingToegestaan, Verlengingsgrond.aanwezig] using h

/-- De langste gewone termijn is een jaar. De grens van 21 maanden doet dus alleen iets bij uitstel volgens lid 7. -/
theorem art35_hoogstensEenJaar (g : Verlengingsgrond) (n : Nat) (h : Behandeling.gewoon.verlengingToegestaan g n = true) : 6 + n ≤ 12 := by
  simp [Behandeling.verlengingToegestaan, Behandeling.verlengbaarMet] at h
  rcases h with rfl | ⟨_, h⟩
  · omega
  · have := of_decide_eq_true h
    omega

/-- Uitstel wegens de toestand in het land van herkomst kan niet in de versnelde procedure. -/
theorem art35_lid7_nietVersneld (o t g : Bool) : art35_lid7_uitstelMogelijk .versneld o t g = false := rfl

set_option maxRecDepth 8000 in
/-- Een verzoek van 12 juni 2026, de eerste dag. Zes maanden later is een zaterdag, dus de laatste dag is maandag 14 december. Versneld is
het maandag 14 september en bij een laat verzoek vrijdag 26 juni. -/
theorem art35_eersteDag :
    Kalender.datumVan (art35_uiterlijk .gewoon (Datum.nr ⟨2026, 6, 12⟩)) = ⟨2026, 12, 14⟩ ∧
    Kalender.datumVan (art35_uiterlijk .versneld (Datum.nr ⟨2026, 6, 12⟩)) = ⟨2026, 9, 14⟩ ∧
    Kalender.datumVan (art35_uiterlijk .laatNaTerugkeerbesluit (Datum.nr ⟨2026, 6, 12⟩)) = ⟨2026, 6, 26⟩ := by decide

/-- Een ontvankelijk volgend verzoek gaat altijd versneld, ook bij een kind zonder begeleiding. Een volgend verzoek zonder nieuws moet juist worden afgewezen als niet-ontvankelijk (art. 38 lid 2); dan
gelden de twee maanden voor het onderzoek naar de ontvankelijkheid. -/
theorem volgendVerzoek_behandeling (m : Bool) :
    behandelingTenGronde m [.volgendVerzoek] = .versneld ∧ NietOntvankelijk.volgendVerzoekZonderNieuws.verplicht = true ∧
    NietOntvankelijk.volgendVerzoekZonderNieuws.behandeling = .ontvankelijkheid := by cases m <;> decide

/-- Alleen bij een volgend verzoek zonder nieuws heeft de beslissingsautoriteit geen keuze. -/
theorem art38_enigePlicht (g : NietOntvankelijk) : g.verplicht = true ↔ g = .volgendVerzoekZonderNieuws := by cases g <;> decide

/-- Uitstel duurt van het einde van de zes maanden tot hooguit maand 21. In die tijd moet de situatie in het land van herkomst minstens drie keer opnieuw zijn bekeken. -/
theorem art35_lid7_drieKeer : (21 - 6) / art35_lid7_heronderzoekMaanden = 3 := by decide

end Wetgeving.Procedureverordening
