import Wetgeving.Europa.Procedurerichtlijn.H03.Behandeling
import Wetgeving.Europa.Procedureverordening.H06.Toepassing
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.NietTijdig
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Uitspraakregels
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Beslistermijn
import Wetgeving.Rijk.Vreemdelingenwet2000.H07.NietTijdig2026

/-!
# Rb. Den Haag, zittingsplaats Amsterdam, 3 december 2026: de vier zaken nagerekend

Bron: [ECLI:NL:RBDHA:2026:35910](https://uitspraken.rechtspraak.nl/details?id=ECLI:NL:RBDHA:2026:35910), r.o. 11–15.
-/

namespace Rechtspraak.DwangsomAsielAmsterdamRb2026

open Wetgeving Vreemdelingenwet2000 Awb BesluitProceskostenBestuursrecht

/-- Aangenomen is dat de uitspraak op de uitspraakdatum is verzonden. -/
def uitspraakdatum : Datum := ⟨2026, 12, 3⟩

/-- Een van de vier zaken. -/
structure Zaak where
  aanvraag : Datum
  beroep : Datum
  /-- Dwangsom in euro per dag, en het maximum dat de rechtbank daaraan verbindt. -/
  perDag : Nat
  maximum : Nat
  /-- De gemachtigde krijgt een punt voor de zitting. -/
  zitting : Bool := true
  deriving DecidableEq, Repr

@[overweging "11", overweging "11.4"] def eiseresI : Zaak := ⟨⟨2022, 8, 3⟩, ⟨2026, 10, 18⟩, 250, 37500, true⟩
@[overweging "12", overweging "12.4"] def eiseresII : Zaak := ⟨⟨2025, 9, 2⟩, ⟨2026, 10, 22⟩, 100, 15000, true⟩
@[overweging "13", overweging "13.4"] def eiserI : Zaak := ⟨⟨2024, 8, 4⟩, ⟨2026, 10, 20⟩, 100, 15000, true⟩
/-- Deze zaak gaat over een machtiging tot voorlopig verblijf voor gezinsleden, niet over asiel. -/
@[overweging "14", overweging "14.4"] def eiserII : Zaak := ⟨⟨2024, 4, 23⟩, ⟨2026, 10, 26⟩, 250, 37500, false⟩

/-- Alle beroepen zijn van na 16 oktober 2026. Het overgangsrecht houdt het oude art. 71b dus voor geen van hen in stand, en de
rechtbank moest aan de toets aan het Unierecht toekomen. -/
@[overweging "2"]
theorem nieuwRecht (uiterste : Dag) :
    ∀ z ∈ [eiseresI, eiseresII, eiserI, eiserII], stb2026_315_artIB_versie uiterste z.beroep.nr = .oktober2026 := by
  intro z hz
  apply stb2026_315_artIB_laterBeroep
  revert z
  decide

/-- De bijlage drukt art. 31 van de richtlijn en art. 35 van de verordening allebei af, zonder te zeggen welke geldt. De drie asielaanvragen zijn
van vóór 12 juni 2026, dus het zijn de richtlijn en art. 42 (oud) van de wet. Eiser II vraagt geen asiel; voor hem doet dit er niet toe. -/
@[overweging "11", overweging "12", overweging "13"]
theorem oudeBeslistermijn :
    ∀ z ∈ [eiseresI, eiseresII, eiserI],
      Procedureverordening.art79_lid3_procedurerecht z.aanvraag.nr = .richtlijn2013_32 ∧
      stb2026_127_artIX_lid6_oudeBeslistermijn z.aanvraag.nr = true := by decide

set_option maxRecDepth 8000 in
/-- R.o. 11.3, 12.3 en 13.3: in de drie asielzaken is de termijn van zes maanden voorbij, en bij eiseres I en eiser I ook de
grens van 21 maanden. Bij eiseres II niet; dat zegt de rechtbank ook niet. -/
@[overweging "11.3", overweging "12.3", overweging "13.3"]
theorem termijnen_verstreken :
    (∀ z ∈ [eiseresI, eiseresII, eiserI], (art42_lid1_uitersteBeslisdatum z.aanvraag).nr < z.beroep.nr) ∧
    [eiseresI, eiseresII, eiserI].map
      (fun z => decide (Procedurerichtlijn.art31_lid5_uiterlijk z.aanvraag.nr < uitspraakdatum.nr))
      = [true, false, true] := by decide

/-- De opdracht met dwangsom (art. 8:55d lid 1 en 2 Awb), met de standaardtermijn van twee weken. -/
@[overweging "11.2", overweging "15"]
def Zaak.opdracht (z : Zaak) : Beslisopdracht where
  verzonden := uitspraakdatum.nr
  dwangsomPerDag := z.perDag

set_option maxRecDepth 8000 in
/-- De minister moet in alle zaken beslissen tot en met 17 december 2026. Dat is drie dagen later dan de 14 december (vier weken
na de zitting) waar hij bij eiseres I om vroeg, zoals r.o. 11.3 zegt. -/
@[overweging "11.3", overweging "15"]
theorem uiterlijk17december :
    (∀ z ∈ [eiseresI, eiseresII, eiserI, eiserII], z.opdracht.uitersteDag = some (Datum.nr ⟨2026, 12, 17⟩)) ∧
    Datum.nr ⟨2026, 11, 16⟩ + weken 4 = Datum.nr ⟨2026, 12, 14⟩ := by decide

/-- Elk maximum is bereikt na 150 dagen te laat. Het staat niet in art. 8:55d; de rechtbank neemt het uit landelijk beleid. -/
@[overweging "11.4", overweging "12.4", overweging "13.4", overweging "14.4"]
theorem maximum_na150dagen :
    ∀ z ∈ [eiseresI, eiseresII, eiserI, eiserII], z.perDag * 150 = z.maximum := by decide

set_option maxRecDepth 8000 in
/-- Dat is op 16 mei 2027 (`Beslisopdracht.verbeurd` zonder maximum geeft dan precies het maximum). -/
theorem maximum_op16mei2027 :
    ∀ z ∈ [eiseresI, eiseresII, eiserI, eiserII], z.opdracht.verbeurd (Datum.nr ⟨2027, 5, 16⟩) = z.maximum := by decide

/-- De proceskosten, in eurocent. -/
def Zaak.kosten (z : Zaak) : Nat :=
  art8_75_kosten waarde2026.beroep .gemiddeld [⟨.beroepschrift, true⟩, ⟨.zitting, z.zitting⟩]

/-- R.o. 11.5, 12.5, 13.5 en 14.5: drie keer € 1.868 en één keer € 934, zonder punt voor de zitting. -/
@[overweging "11.5", overweging "12.5", overweging "13.5", overweging "14.5"]
theorem proceskosten : [eiseresI, eiseresII, eiserI, eiserII].map Zaak.kosten = [186800, 186800, 186800, 93400] := by
  decide

/-- Het dictum verklaart de beroepen gegrond, maar vernietigt niets. Volgens art. 8:72 lid 1 Awb hoort bij gegrond een
vernietiging; Haarlem spreekt die wel uit. Voor de opdracht en de dwangsom maakt het niet uit: die steunen op art. 8:55d. -/
@[overweging "15"]
theorem dictum_zonderVernietiging (z : Zaak) :
    ({ uitspraak := .gegrond, vernietigd := false, dwangsom := some (.perTijdseenheid z.perDag (some z.maximum)) } : Dictum).mogelijk = false ∧
    ({ uitspraak := .gegrond, vernietigd := true, dwangsom := some (.perTijdseenheid z.perDag (some z.maximum)) } : Dictum).mogelijk = true :=
  ⟨rfl, rfl⟩

end Rechtspraak.DwangsomAsielAmsterdamRb2026
