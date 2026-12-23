import Rechtspraak.GerechtshofArnhemLeeuwarden.AanmaningskostenRenkumHof2025.Kader

/-!
# Hof Arnhem-Leeuwarden 18 maart 2025: volgt de bevestiging uit de motivering?

Bron: [ECLI:NL:GHARL:2025:1594](https://uitspraken.rechtspraak.nl/details?id=ECLI:NL:GHARL:2025:1594). Wat de rechtbank
vaststelde, komt uit [ECLI:NL:RBGEL:2023:2695](https://uitspraken.rechtspraak.nl/details?id=ECLI:NL:RBGEL:2023:2695).
-/

namespace Rechtspraak.AanmaningskostenRenkumHof2025

open Wetgeving Awb BesluitProceskostenBestuursrecht

/-- Wat het hof vaststelt. Of alle bijkomende verzoeken zijn toegewezen en of er nog belang was bij een oordeel over de
uitspraak op bezwaar zelf, zegt het niet. -/
@[overweging "2.5", overweging "2.8", overweging "2.10", overweging "2.11", overweging "2.12"]
def vaststellingen : Vaststellingen where
  nietTijdig := some true              -- 2.5
  primairTegemoet := some true         -- 2.10
  lezing := some .alleenBezwaar        -- 2.10
  belangNietTijdig := some false       -- 2.11
  tweedeBeroepOpTijd := some false     -- 2.8
  beroepschriftNodig := some true      -- 2.12
  zittingNodig := some false           -- 2.12
  gewicht := some .licht               -- 2.12

/-- De motivering draagt de bevestiging: zij volgt, wat er ook op de open punten had gestaan. -/
theorem bevestiging_gedragen : draagkracht vaststellingen.aanvullingen bevestigt = .draagt := by decide

/-- Hetzelfde voor elk oordeel dat bij de vaststellingen past. -/
theorem bevestiging_volgt (o : Oordelen) (h : vaststellingen.strookt o) : bevestigt o = true :=
  draagkracht_draagt bevestiging_gedragen o (vaststellingen.volledig o h)

/-! ## Waar de beslissing op rust -/

/-- De lezing van art. 6:20 lid 3 Awb is nodig. Zonder die keuze is de motivering onvolledig: het hof zegt niet of er
over de kosten van het bezwaar nog iets te wensen overbleef. -/
theorem lezing_nodig :
    draagkracht { vaststellingen with lezing := none }.aanvullingen bevestigt = .onvolledig := by decide

/-- Ook de termijnoverschrijding is nodig. Was het beroep van 25 november 2022 toch op tijd of verschoonbaar te laat,
dan had het hof ook moeten zeggen of er nog belang bij was. -/
theorem termijn_nodig :
    draagkracht { vaststellingen with tweedeBeroepOpTijd := none }.aanvullingen bevestigt = .onvolledig := by
  decide

/-- De rechtbank vond ook bij de uitspraak op bezwaar zelf geen belang meer, ook niet voor de kosten en de dwangsom
(haar rov. 18). Met dat oordeel doen de lezing en de termijn er niet toe. -/
theorem metOordeelRechtbank_gedragen :
    draagkracht { vaststellingen with
      lezing := none, tweedeBeroepOpTijd := none, belangUitspraak := some false }.aanvullingen bevestigt
      = .draagt := by decide

/-! ## Horen -/

/-- Rov. 2.10: het bezwaar was gegrond en de kosten zijn vernietigd, dus horen hoefde niet, ook niet over de
kostenvergoeding (HR 2019, rov. 2.4). Aangenomen is dat er geen andere belanghebbenden waren. -/
@[overweging "2.10"]
theorem horen_nietVerplicht (neven : Bool) :
    HorenNevenverzoekenHR2019.moetHoren ⟨true, neven⟩ false = false := rfl

/-! ## Proceskosten en griffierecht -/

/-- Rov. 2.12: 1 punt × 0,5 × € 837 = € 418,50. -/
@[overweging "2.12"]
theorem kosten_rechtbank :
    art8_75_kosten waarde2023.beroep .licht [⟨.beroepschrift, true⟩, ⟨.zitting, false⟩] = 41850 := by decide

/-- Telt de zitting mee, dan is het € 837. Dat verschil hangt alleen af van het oordeel dat de zitting voor dit beroep
niet nodig was. -/
theorem kosten_metZitting :
    art8_75_kosten waarde2023.beroep .licht [⟨.beroepschrift, true⟩, ⟨.zitting, true⟩] = 83700 := by decide

/-- Bij welke oordelen de rechtbank op € 418,50 uitkomt: een lichte zaak zonder zitting, of een zeer lichte zaak met
zitting. -/
theorem kosten_iff (o : Oordelen) (hn : o.nietTijdig = true) (hb : o.beroepschriftNodig = true) :
    proceskosten o = 41850 ↔
      (o.gewicht = .licht ∧ o.zittingNodig = false) ∨ (o.gewicht = .zeerLicht ∧ o.zittingNodig = true) := by
  obtain ⟨n, p, q, l, b, t, u, s, z, g⟩ := o
  cases hn; cases hb
  cases z <;> cases g <;> simp [proceskosten, ProceskostenNietTijdigHR2012.behoortTeVeroordelen] <;> decide

/-- Rov. 1.5: de vergoeding voor het bezwaar, € 269, is het volle forfait van 2022: 1 punt, gemiddeld gewicht. -/
@[overweging "1.5"]
theorem kosten_bezwaar : art2_lid1_rechtsbijstand waarde2022.bezwaarBelasting .gemiddeld [.bezwaarschrift] = 26900 := by
  decide

/-- Rov. 1.7: het griffierecht van € 50 mocht worden vergoed, maar moest niet, omdat het beroep niet-ontvankelijk is
(art. 8:74 lid 2 Awb). -/
@[overweging "1.7"]
theorem griffierecht_mocht :
    art8_74_toegestaan .nietOntvankelijk 50 50 = true ∧ art8_74_lid1_moetVergoeden .nietOntvankelijk = false := by
  decide

end Rechtspraak.AanmaningskostenRenkumHof2025
