import Rechtspraak.RaadVanState.MoratoriumSyrieRvS2026.Maatstaf
import Wetgeving.Europa.Procedureverordening.H07.Toepassing
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H06.NietTijdigBeslissen
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Uitspraakregels
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Beslistermijn
import Wetgeving.Rijk.Vreemdelingenwet2000.H07.NietTijdig2026

/-!
# Rb. Den Haag, zittingsplaats Haarlem, 24 december 2026: de twee zaken nagerekend

Bron: [ECLI:NL:RBDHA:2026:38403](https://uitspraken.rechtspraak.nl/details?id=ECLI:NL:RBDHA:2026:38403), r.o. 4.1 en 9–11.
-/

namespace Rechtspraak.DwangsomAsielHaarlemRb2026

open Wetgeving Vreemdelingenwet2000 Awb BesluitProceskostenBestuursrecht

/-- De uitspraakdatum volgens de metadata van de uitspraak. In de tekst is de datum niet ingevuld. Aangenomen is dat de
uitspraak die dag is verzonden. -/
def uitspraakdatum : Datum := ⟨2026, 12, 24⟩

@[overweging "9"] def aanvraag1 : Datum := ⟨2024, 8, 9⟩
@[overweging "9"] def ingebrekestelling1 : Datum := ⟨2026, 10, 14⟩
@[overweging "10"] def aanvraag2 : Datum := ⟨2026, 4, 15⟩
@[overweging "10"] def ingebrekestelling2 : Datum := ⟨2026, 10, 19⟩

/-! ## Welk recht geldt -/

/-- R.o. 4.1: op beide aanvragen zijn de Procedurerichtlijn en de beslistermijn van art. 42 (oud) van toepassing. De rechtbank
komt daar via "een redelijke uitleg" uit rechtszekerheid. Het staat met zoveel woorden in art. 79 lid 3 van de
Procedureverordening en in art. IX lid 6 onder c van Stb. 2026, 127. -/
@[overweging "4.1"]
theorem oudeBeslistermijn :
    (∀ a ∈ [aanvraag1, aanvraag2],
      Procedureverordening.art79_lid3_procedurerecht a.nr = .richtlijn2013_32 ∧
      stb2026_127_artIX_lid6_oudeBeslistermijn a.nr = true) := by decide

/-- R.o. 10.1: de voornemenprocedure geldt niet meer voor eiser 2. Hij is nog niet gehoord, dus er is geen voornemen
uitgebracht. Volgens r.o. 4.1 zou het recht van de aanvraagdatum gelden, en dan juist wel; het overgangsrecht (art. IX lid 1)
geeft de rechtbank hier gelijk. -/
@[overweging "10.1"]
theorem voornemen_vervallen : stb2026_127_artIX_lid1_oudeVoornemenprocedure false = false := rfl

/-- Voor beide zaken geldt art. 71b zoals het luidt sinds 16 oktober 2026. De uitspraak noemt de datum van beroep niet. Dat
hoeft ook niet: na de ingebrekestelling moesten twee weken verstrijken, dus een ontvankelijk beroep is van na die dag. -/
@[overweging "9", overweging "10"]
theorem nieuwRecht (uiterste ingebreke beroep : Dag) (hi : ingebreke ∈ [ingebrekestelling1.nr, ingebrekestelling2.nr])
    (h : art6_12_kanIndienen uiterste (some ingebreke) false beroep = true) :
    stb2026_315_artIB_versie uiterste beroep = .oktober2026 := by
  apply stb2026_315_artIB_laterBeroep
  have h1 : inwerkingOktober2026.nr ≤ ingebrekestelling1.nr + 14 := by decide
  have h2 : inwerkingOktober2026.nr ≤ ingebrekestelling2.nr + 14 := by decide
  have h3 : ingebreke + 14 < beroep := by
    simp only [art6_12_kanIndienen, Bool.and_eq_true, Bool.false_or, Option.any_some, decide_eq_true_eq] at h
    exact h.2
  rcases List.mem_cons.1 hi with rfl | hi
  · exact Nat.le_of_lt (Nat.lt_of_le_of_lt h1 h3)
  · rcases List.mem_cons.1 hi with rfl | hi
    · exact Nat.le_of_lt (Nat.lt_of_le_of_lt h2 h3)
    · cases hi

/-! ## Eiser 1 -/

/-- De beslistermijn van eiser 1 zonder moratorium: tot en met 9 februari 2025. -/
@[overweging "9"]
theorem termijn1_zonderMoratorium : art42_lid1_uitersteBeslisdatum aanvraag1 = ⟨2025, 2, 9⟩ := by decide

/-- De uiterste beslisdag van eiser 1, met het moratorium. -/
def uiterste1 (v : Beslisverlenging := {}) : Dag :=
  MoratoriumSyrieRvS2026.uitersteMetMoratorium aanvraag1.nr (art42_lid1_uitersteBeslisdatum aanvraag1 v).nr
    MoratoriumSyrieRvS2026.eerste.nr MoratoriumSyrieRvS2026.laatste.nr

set_option maxRecDepth 8000 in
/-- R.o. 9 noemt 9 augustus 2025: zes maanden verder. In dagen geteld duurde het moratorium 182 dagen en is het 10 augustus
2025. Dat verschil doet er niet toe. -/
@[overweging "9"]
theorem termijn1_eenDagVerschil :
    Kalender.datumVan (uiterste1 {}) = ⟨2025, 8, 10⟩ ∧
    (art42_lid1_uitersteBeslisdatum aanvraag1).plusMaanden 6 = ⟨2025, 8, 9⟩ := by decide

set_option maxRecDepth 8000 in
/-- De grens van 21 maanden (art. 31 lid 5 Procedurerichtlijn) verstreek op 9 mei 2026. -/
@[overweging "9.1", overweging "9.1.1"]
theorem grens1 : Procedurerichtlijn.art31_lid5_uiterlijk aanvraag1.nr = Datum.nr ⟨2026, 5, 9⟩ := by decide

set_option maxRecDepth 8000 in
/-- Het beroep van eiser 1 kon worden ingesteld, hoe de minister de termijn ook had verlengd: de grens van 21 maanden was bij
de ingebrekestelling al voorbij. -/
@[overweging "9"]
theorem beroep1_mogelijk (v : Beslisverlenging) (beroep : Dag) (h : ingebrekestelling1.nr + 14 < beroep) :
    art6_12_kanIndienen (uiterste1 v) (some ingebrekestelling1.nr) false beroep = true := by
  have h1 : uiterste1 v ≤ Datum.nr ⟨2026, 5, 9⟩ := by
    rw [← grens1]; exact MoratoriumSyrieRvS2026.nooitNa21Maanden ..
  have h2 : Datum.nr ⟨2026, 5, 9⟩ < ingebrekestelling1.nr := by decide
  simp only [art6_12_kanIndienen, Bool.and_eq_true, decide_eq_true_eq, Option.any_some, Bool.false_or]
  exact ⟨Nat.lt_of_le_of_lt h1 (Nat.lt_trans h2 (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h)), h⟩

/-! ## Eiser 2 -/

/-- R.o. 10: de beslistermijn van eiser 2 liep tot en met 15 oktober 2026, dus de ingebrekestelling was op tijd. -/
@[overweging "10"]
theorem termijn2 :
    art42_lid1_uitersteBeslisdatum aanvraag2 = ⟨2026, 10, 15⟩ ∧
    (art42_lid1_uitersteBeslisdatum aanvraag2).nr < ingebrekestelling2.nr := by decide

set_option maxRecDepth 8000 in
/-- Bij eiser 2 hangt het er wel van af dat de minister niet heeft verlengd (art. 42 lid 4). Met negen maanden erbij was de
termijn bij de uitspraak nog niet verstreken en was het beroep te vroeg. De uitspraak zegt over verlenging niets. -/
theorem termijn2_metVerlenging :
    art42_lid1_uitersteBeslisdatum aanvraag2 { lid4 := 9 } = ⟨2027, 7, 15⟩ ∧
    art6_12_kanIndienen (art42_lid1_uitersteBeslisdatum aanvraag2 { lid4 := 9 }).nr (some ingebrekestelling2.nr) false
      uitspraakdatum.nr = false := by decide

/-! ## De nieuwe termijnen -/

/-- De nieuwe termijnen in weken. Dat zij "redelijk" zijn (art. 71c Vw 2000), is het oordeel van de rechtbank. -/
@[overweging "9.1.1"] def nieuweWeken1 : Nat := 4
/-- R.o. 10.1.1: acht weken voor het gehoor en vier voor het besluit. -/
@[overweging "10.1.1"] def nieuweWeken2 : Nat := 8 + 4

/-- De laatste dag van een nieuwe termijn. De Algemene termijnenwet geldt niet: de termijn staat niet in een wet. -/
def nieuweUiterste (n : Nat) : Option Dag := (art71c_opdracht true (weken n)).map (uitspraakdatum.nr + ·)

set_option maxRecDepth 8000 in
/-- De minister moet beslissen tot en met 21 januari 2027 (eiser 1) en 18 maart 2027 (eiser 2). -/
@[overweging "9.1.1", overweging "10.1.1"]
theorem nieuweTermijnen :
    (nieuweUiterste nieuweWeken1).map Kalender.datumVan = some ⟨2027, 1, 21⟩ ∧
    (nieuweUiterste nieuweWeken2).map Kalender.datumVan = some ⟨2027, 3, 18⟩ := by decide

set_option maxRecDepth 8000 in
/-- Tegenover de grens van 21 maanden. Bij eiser 1 is die al verstreken en ligt de nieuwe termijn er 257 dagen voorbij; dat
gebeurt bij elke termijn die nog kan worden gesteld. Bij eiser 2 loopt de grens tot en met 15 januari 2028 en blijft de nieuwe
termijn er ruim binnen. -/
@[overweging "9.1.1", overweging "10.1.1"]
theorem tegenoverGrens :
    Procedurerichtlijn.art31_lid5_uiterlijk aanvraag1.nr < uitspraakdatum.nr ∧
    (nieuweUiterste nieuweWeken1).map (· - Procedurerichtlijn.art31_lid5_uiterlijk aanvraag1.nr) = some 257 ∧
    Kalender.datumVan (Procedurerichtlijn.art31_lid5_uiterlijk aanvraag2.nr) = ⟨2028, 1, 15⟩ ∧
    (nieuweUiterste nieuweWeken2).any (· < Procedurerichtlijn.art31_lid5_uiterlijk aanvraag2.nr) = true := by decide

/-! ## Dictum en proceskosten -/

/-- Het dictum in beide zaken: gegrond, vernietigd, en een opdracht zonder dwangsom. -/
@[overweging "11"]
def dictum (termijnInWeken : Nat) : Dictum where
  uitspraak := .gegrond
  vernietigd := true
  daarna := .opdracht false (some (weken termijnInWeken))
  lid3NietMogelijk := true

@[overweging "11"]
theorem dictum_mogelijk (n : Nat) : (dictum n).mogelijk = true := rfl

/-- R.o. 9.3 en 10.3: € 1.868 is 2 punten × € 934 × 1. -/
@[overweging "9.3", overweging "10.3"]
theorem proceskosten :
    art8_75_kosten waarde2026.beroep .gemiddeld [⟨.beroepschrift, true⟩, ⟨.zitting, true⟩] = 186800 := by decide

/-- De rechtbank noemt het gewicht van de zaak niet. Bij dit bedrag kan het alleen "gemiddeld" zijn. -/
theorem proceskosten_gewicht (g : Gewicht) :
    art8_75_kosten waarde2026.beroep g [⟨.beroepschrift, true⟩, ⟨.zitting, true⟩] = 186800 ↔ g = .gemiddeld := by
  cases g <;> decide

end Rechtspraak.DwangsomAsielHaarlemRb2026
