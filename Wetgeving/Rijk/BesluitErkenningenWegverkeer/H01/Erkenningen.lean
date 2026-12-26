import Basis.Kalender
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H05.AlgemeneBepalingen
import Wetgeving.Rijk.Wegenverkeerswet1994.H01ba.Erkenningen
import Wetgeving.Rijk.Wegenverkeerswet1994.H10.BoeteErkenningen
import Wetgeving.Rijk.Wegenverkeerswet1994.H13.Overgangsrecht

/-!
# Besluit erkenningen wegverkeer: welke erkenningen er zijn (art. 2–18, 21, 22 en 29)

Bron: BWBR0051671, toestand 4 juli 2026. <https://wetten.overheid.nl/BWBR0051671/2026-07-04>

Art. 4aud van de Wegenverkeerswet 1994 laat een algemene maatregel van bestuur bepalen welke handelingen een bedrijf voor de RDW mag
doen. Dit is die maatregel. Hij trad op 4 juli 2026 in werking en werkt terug tot en met 1 januari 2026 (Stb. 2026, 173).
-/

namespace Wetgeving.BesluitErkenningenWegverkeer

open Wegenverkeerswet1994 (Erkenningen Handelingsterrein OudeErkenning Erkenningsovertreding)

/-- De erkenningen voor specifieke handelingen. -/
@[artikel "2", artikel "3", artikel "4", artikel "5", artikel "6", artikel "7", artikel "8", artikel "9", artikel "10",
  artikel "11", artikel "12", artikel "14", artikel "15", artikel "16", artikel "17", artikel "18"]
inductive Erkenning where
  /-- Art. 2: voertuigen in voorraad hebben voor verkoop, verhuur, lease of demontage. -/
  | bedrijfsvoorraad
  /-- Art. 3. -/
  | tenaamstellenVoorDerden
  /-- Art. 4. -/
  | tenaamstellenUitVoorraad
  /-- Art. 5. -/
  | inschrijvenZonderOnderzoek
  /-- Art. 6. -/
  | inschrijvenMetOnderzoek
  /-- Art. 7. -/
  | handelaarskenteken
  /-- Art. 8. -/
  | demontage
  /-- Art. 9. -/
  | export
  /-- Art. 10. -/
  | foliefabrikant
  /-- Art. 11: maakt blanco kentekenplaten. -/
  | lamineerder
  /-- Art. 12. -/
  | kentekenplaatfabrikant
  /-- Art. 14. -/
  | apk
  /-- Art. 15. -/
  | wijzigingGoedkeuring
  /-- Art. 16. -/
  | gasinstallaties
  /-- Art. 17: aantekeningen in het register bij lease en financiering. -/
  | voorbehoudEnVerplichtingen
  /-- Art. 18: de erkenning van art. 9.1 lid 1 van de Arbeidstijdenwet geldt ook als erkenning op grond van art. 4aud. -/
  | tachografen
  deriving DecidableEq, Repr

/-- Op welk terrein van art. 4aud lid 1 van de wet de erkenning ligt. Het besluit zegt dat niet zelf; dit is onze indeling. -/
@[artikel "2", artikel "7", artikel "12", artikel "14", artikel "16"]
def Erkenning.terrein : Erkenning → Handelingsterrein
  | .foliefabrikant | .lamineerder | .kentekenplaatfabrikant | .handelaarskenteken => .kentekenplaten
  | .apk => .keuringVoertuigen
  | .wijzigingGoedkeuring | .gasinstallaties | .tachografen => .inbouwOnderdelen
  | _ => .registratieKentekenregister

/-! ## De apk en het handelaarskenteken -/

/-- Art. 14 lid 1: een bedrijf met de erkenning apk mag een keuringsrapport afgeven, behalve voor een bus. `vanToepassing`: art. 72
van de wet geldt voor het voertuig. -/
@[artikel "14" 1]
def art14_magRapportAfgeven (e : Erkenningen Erkenning) (basisGeschorst : Bool) (geschorst : Erkenning → Bool)
    (vanToepassing bus : Bool) : Bool :=
  e.magNu basisGeschorst geschorst .apk && vanToepassing && !bus

/-- Een geschorste garage mag niets afgeven, en een bus keurt alleen de RDW zelf. -/
theorem art14_geschorstOfBus (e : Erkenningen Erkenning) (g : Erkenning → Bool) (b v : Bool) :
    art14_magRapportAfgeven e true g v b = false ∧ art14_magRapportAfgeven e b g v true = false := by
  simp [art14_magRapportAfgeven, Erkenningen.magNu]

/-- Waarvoor een handelaarskenteken wordt gebruikt (art. 7). -/
@[artikel "7"]
inductive Handelaarsgebruik where
  /-- a: voertuigen van anderen herstellen, bewerken of reinigen, bedrijfsmatig en in opdracht. -/
  | werkVoorDerden
  /-- b: activiteiten op grond van een andere erkenning. -/
  | eigenActiviteit
  deriving DecidableEq, Repr

/-- Art. 7: het gebruik is toegestaan. Voor eigen activiteiten is ook een erkenning bedrijfsvoorraad of inschrijven nodig. -/
@[artikel "7"]
def art7_magGebruiken (e : Erkenningen Erkenning) : Handelaarsgebruik → Bool
  | .werkVoorDerden => e.basis && e.specifiek.contains .handelaarskenteken
  | .eigenActiviteit => e.basis && e.specifiek.contains .handelaarskenteken &&
      [Erkenning.bedrijfsvoorraad, .inschrijvenZonderOnderzoek, .inschrijvenMetOnderzoek].any e.specifiek.contains

/-- Een werkplaats met alleen een handelaarskenteken mag er auto's van klanten mee rijden, maar geen auto's die zij zelf verkoopt. -/
theorem art7_alleenWerkplaats :
    art7_magGebruiken ⟨true, [.handelaarskenteken]⟩ .werkVoorDerden = true ∧
      art7_magGebruiken ⟨true, [.handelaarskenteken]⟩ .eigenActiviteit = false ∧
      art7_magGebruiken ⟨true, [.handelaarskenteken, .bedrijfsvoorraad]⟩ .eigenActiviteit = true := by decide

/-! ## Handhaving (art. 21 en 22) -/

/-- Art. 21 en 22: een voorwaarde bij deze erkenning kan met een last onder bestuursdwang en met een boete worden gehandhaafd. Voor
tachografen geldt dat niet. -/
@[artikel "21", artikel "22"]
def art21_art22_handhaafbaar : Erkenning → Bool
  | .tachografen => false
  | _ => true

/-- Zo vult het besluit de wet in: elke voorwaarde is een beboetbaar feit, behalve bij tachografen. -/
theorem art22_beboetbaar (e : Erkenning) :
    (Erkenningsovertreding.voorwaarde (art21_art22_handhaafbaar e)).beboetbaar = (e != .tachografen) ∧
      Wegenverkeerswet1994.art169a_lid2_lastMogelijk (.voorwaarde true) (art21_art22_handhaafbaar e) = (e != .tachografen) := by
  cases e <;> decide

/-- Art. 30 met Stb. 2026, 173: de dag waarop het besluit in werking trad. -/
@[artikel "30"]
def art30_inwerking : Datum := ⟨2026, 7, 4⟩

/-- Stb. 2026, 173: tot en met deze dag werkt het besluit terug. -/
@[artikel "30"]
def art30_terugTot : Datum := ⟨2026, 1, 1⟩

/-- **De terugwerkende kracht helpt niet bij boetes.** Voor een overtreden voorwaarde uit de eerste helft van 2026 kan de RDW geen
boete opleggen, want overtreding en sanctie moeten vóór de gedraging zijn omschreven (art. 5:4 lid 2 Awb). Interpretatiekeuze: een
besluit dat nog niet werkt, omschrijft nog niets, ook al stond de tekst sinds oktober 2025 in het Staatsblad. -/
theorem art22_nietMetTerugwerkendeKracht (gedraging : Dag) (f : Awb.Sanctiefeiten)
    (h : f.voorafOmschreven = decide (art30_inwerking.nr ≤ gedraging)) (h1 : art30_terugTot.nr ≤ gedraging)
    (h2 : gedraging < art30_inwerking.nr) :
    Awb.art5_4_7_magOpleggen .bestraffendeSanctie f = false ∧ art30_terugTot.nr < art30_inwerking.nr := by
  have : decide (art30_inwerking.nr ≤ gedraging) = false := decide_eq_false (Nat.not_le.mpr h2)
  exact ⟨by simp [Awb.art5_4_7_magOpleggen, h, this], Nat.lt_of_le_of_lt h1 h2⟩

/-! ## Oude erkenningen (art. 29) -/

/-- Art. 29 lid 1: als welke nieuwe erkenning een oude geldt. Staan er meer in de lijst, dan hangt het ervan af waarover de oude
ging. -/
@[artikel "29" 1]
def art29_lid1_geldtAls : OudeErkenning → List Erkenning
  | .art61a => [.tenaamstellenVoorDerden]
  | .art62 => [.bedrijfsvoorraad]
  | .art66a => [.export]
  | .art70a => [.foliefabrikant, .lamineerder, .kentekenplaatfabrikant]
  | .art83 => [.apk]
  | .art100 => [.wijzigingGoedkeuring, .gasinstallaties]
  | .art92 | .art106a => []

/-- **Twee oude erkenningen blijven leeg.** De wet zet ook erkenningen voor inbouw (92) en schadevoertuigen (106a) over en geeft er
een basiserkenning bij, maar dit besluit wijst er geen handeling voor aan. Zie BEVINDINGEN.md. -/
theorem art29_leeg (o : OudeErkenning) :
    Wegenverkeerswet1994.art1_lid1_erkenninghouder (Wegenverkeerswet1994.art186c_overgezet [o]) = true ∧
      ((art29_lid1_geldtAls o).isEmpty = true ↔ o = .art92 ∨ o = .art106a) := by
  cases o <;> decide

/-- Een garage die voor 2026 mocht keuren, mag dat nog steeds, en krijgt er geen ander soort werk bij. -/
theorem art29_apkBlijftApk (v : Bool) :
    art14_magRapportAfgeven ⟨true, art29_lid1_geldtAls .art83⟩ false (fun _ => false) v false = v ∧
      (art29_lid1_geldtAls .art83).all (·.terrein == .keuringVoertuigen) = true := by
  cases v <;> decide

end Wetgeving.BesluitErkenningenWegverkeer
