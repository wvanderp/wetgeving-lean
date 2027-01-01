import Wetgeving.Rijk.BesluitVergoedingIncassokosten.Samenhang.BurgerlijkWetboek
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Tekortkoming

/-!
# Samenhang: het besluit en het verzuim van art. 6:81–6:87 BW

Art. 6:96 lid 6 BW eist een aanmaning "na het intreden van het verzuim, bedoeld in artikel 81". Art. 1 van het besluit noemt de verbintenis die volgens art. 6:87 BW is omgezet.
-/

namespace Wetgeving.BesluitVergoedingIncassokosten

open BurgerlijkWetboek

/-- Een veertiendagenbrief; of hij na het intreden van het verzuim komt, volgt uit art. 6:81. -/
def veertiendagenbrief (t : Tekortkoming) (op : Dag) (termijn : Nat := 14) : Aanmaning := ⟨op, t.inVerzuim op, true, termijn⟩

/-- Is de schuldenaar uiterlijk op dag `d` in verzuim geraakt? Anders dan `Tekortkoming.inVerzuim` blijft dat zo na een late betaling. De dag van betaling telt mee: wie de dag na de termijn betaalt, liet haar verstrijken (art. 6:83 onder a). Betalen op of voor de dag van opeisbaarheid is op tijd.
Zo rekent ook `Tekortkoming.heeftSchadevordering`; maar de vervroegde gevolgen van art. 6:80 en blijvende onmogelijkheid zonder verzuim (art. 6:74 lid 2) tellen hier niet. Bij een consument volgt dat uit lid 6, dat het verzuim van art. 81 noemt. Bij een bedrijf, waarvoor lid 6 niet geldt, is het een leeskeuze.
Andere lezing: een bedrijf is redelijke incassokosten (lid 2 onder c) ook verschuldigd als alleen art. 6:80 geldt. -/
def verzuimIngetreden (t : Tekortkoming) (d : Dag) : Bool :=
  t.nagekomen.all (t.opeisbaar < ·) && decide (0 < t.zonderLevering.verzuimdagen (t.nagekomen.elim d (min d) + 1))

/-- **Een veertiendagenbrief vóór of op de vervaldag kost de consument niets**, ook niet als hij daarna nooit betaalt. De schuldeiser moet na de vervaldag opnieuw schrijven. -/
theorem brief_teVroeg (t : Tekortkoming) (op d : Dag) (h : Option Dag) (r : Bool) (b : Option Nat) (s n : Nat) (hv : t.inVerzuim op = false) :
    incassokosten true h (verzuimIngetreden t d) r (some (veertiendagenbrief t op n)) t.nagekomen b s d = 0 := by
  simp [incassokosten, art6_96_bedrag, art6_96_kostenVerschuldigd, Aanmaning.voldoet, veertiendagenbrief, hv]

/-- **Van factuur tot incassokosten.** Vervaldag 1 oktober 2026, brief op 2 oktober, € 50. Tot en met 16 oktober betaalt de consument geen kosten, op 17 oktober € 40. Dezelfde brief op de vervaldag zelf levert nooit iets op. -/
theorem factuur_tijdlijn : let v := Datum.nr ⟨2026, 10, 1⟩
    let t : Tekortkoming := { opeisbaar := v, oorzaak := { krachtensVerkeersopvatting := true }, gronden := [.termijn v] }
    let kosten (op d : Dag) := incassokosten true none (verzuimIngetreden t d) true (some (veertiendagenbrief t op)) none none 5000 d
    kosten (v + 1) (Datum.nr ⟨2026, 10, 16⟩) = 0 ∧ kosten (v + 1) (Datum.nr ⟨2026, 10, 17⟩) = 4000 ∧ kosten v (Datum.nr ⟨2026, 12, 29⟩) = 0 := by decide +kernel

/-- **Wie een dag te laat betaalt, blijft de incassokosten verschuldigd.** Vervaldag 1 oktober 2026, brief op 2 oktober. Betaalt de consument op 17 oktober, dan is op 18 oktober het verzuim voorbij maar de € 40 niet. Betaalde hij op 16 oktober, dan is hij niets verschuldigd. -/
theorem laatBetaald_kostenBlijven : let v := Datum.nr ⟨2026, 10, 1⟩
    let t (betaald : Datum) : Tekortkoming := { opeisbaar := v, nagekomen := some betaald.nr, oorzaak := { krachtensVerkeersopvatting := true }, gronden := [.termijn v] }
    let kosten (betaald : Datum) := incassokosten true none (verzuimIngetreden (t betaald) (Datum.nr ⟨2026, 10, 18⟩)) true (some (veertiendagenbrief (t betaald) (v + 1))) (some betaald.nr) none 5000 (Datum.nr ⟨2026, 10, 18⟩)
    (t ⟨2026, 10, 17⟩).inVerzuim (Datum.nr ⟨2026, 10, 18⟩) = false ∧ kosten ⟨2026, 10, 17⟩ = 4000 ∧ kosten ⟨2026, 10, 16⟩ = 0 := by decide +kernel

/-- **Eén dag te laat betalen is verzuim** (art. 6:83 onder a). Vervaldag 1 oktober 2026, € 5.000 tussen twee bedrijven, met redelijke incassokosten op 2 oktober. Betaling op 2 oktober kost € 625, net als op 3 oktober; betaling op 1 oktober kost niets. Wat op de dag van betaling of later onmogelijk wordt, verandert dat niet. Dat art. 6:80 alleen niet genoeg is, is een leeskeuze, zie `verzuimIngetreden`. -/
theorem eenDagTeLaat : let v := Datum.nr ⟨2026, 10, 1⟩
    let t (betaald : Dag) : Tekortkoming := { opeisbaar := v, nagekomen := some betaald, oorzaak := { krachtensVerkeersopvatting := true }, gronden := [.termijn v] }
    let kosten (betaald d : Dag) := incassokosten false none (verzuimIngetreden (t betaald) d) true none (some betaald) none 500000 d
    kosten (v + 1) (v + 1) = 62500 ∧ kosten (v + 1) (v + 9) = 62500 ∧ kosten (v + 2) (v + 9) = 62500 ∧ kosten v (v + 9) = 0 ∧ kosten (v + 1) v = 0 ∧
    verzuimIngetreden { t (v + 1) with opeisbaar := v + 1 } (v + 9) = false ∧ verzuimIngetreden { t (v + 1) with gronden := [], vervroeging := some (.mededeling (v - 5)) } (v + 9) = false ∧
    [v, v + 1].map (fun s => verzuimIngetreden { t (v + 1) with onmogelijk := some { sinds := s } } (v + 9)) = [false, true] := by decide +kernel

/-- **Een bedrijf dat een dag te laat is, is ook zonder brief en zonder kosten van de schuldeiser € 40 verschuldigd** (art. 6:96 lid 4 BW). Een consument niet. -/
theorem handel_zonderBrief (u s : Nat) : incassokosten false (some u) false false none none none s (u + 1) = 4000 ∧ incassokosten true (some u) false false none none none s (u + 1) = 0 := by
  constructor <;> simp [incassokosten, art6_96_bedrag, art6_96_kostenVerschuldigd, art6_96_lid4_veertigEuro]

/-- Art. 1: waarvoor de vordering dient nadat de schuldeiser een mededeling van art. 6:87 BW deed. -/
@[artikel "1"]
def verbintenisNaMededeling (t : Tekortkoming) (v : Verklaringsvorm) (b : Bezorging) (ondergeschikt : Bool) (d : Dag) : Verbintenis :=
  if t.omgezet v b ondergeschikt d then .vervangendeSchade else .overeenkomst

/-- **Omzetten in schadevergoeding verandert niets aan het tarief**: het besluit blijft gelden. Gewone schadevergoeding, zonder omzetting of vaststelling, valt er wel buiten. -/
theorem omzetting_blijftGelden (t : Tekortkoming) (v : Verklaringsvorm) (b : Bezorging) (o : Bool) (d : Dag) :
    art1_vanToepassing (verbintenisNaMededeling t v b o d) = true ∧ art1_vanToepassing .schade = false := by
  refine ⟨?_, rfl⟩
  unfold verbintenisNaMededeling
  split <;> rfl

end Wetgeving.BesluitVergoedingIncassokosten
