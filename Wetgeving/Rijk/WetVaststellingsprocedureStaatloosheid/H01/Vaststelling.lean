import Basis.Verwijzing
import Basis.Kalender

/-!
# Wet vaststellingsprocedure staatloosheid, art. 2–5: wanneer staatloosheid vaststaat

Bron: BWBR0048458, toestand 1 oktober 2023 (`BWBR0048458_2023-10-01_0.xml`), geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0048458/2024-02-09>. De wet heeft geen hoofdstukken.
-/

namespace Wetgeving.WetVaststellingsprocedureStaatloosheid

/-- Art. 2 lid 1: wie de rechtbank Den Haag om vaststelling kan vragen. -/
@[artikel "2" 1]
def art2_lid1_kanVerzoeken (onmiddellijkBelang woontInNederland zaakAanhangig : Bool) : Bool :=
  onmiddellijkBelang && woontInNederland && !zaakAanhangig

/-- Art. 2 lid 2: de rechtbank stelt staatloosheid vast als haar geen staat is gebleken die de verzoeker als
onderdaan beschouwt. Dat hoeft dus niet te zijn bewezen. -/
@[artikel "2" 2]
def art2_lid2_staatloos (geblekenNationaliteit : Bool) : Bool := !geblekenNationaliteit

/-- Art. 3 lid 2: zolang op een asielaanvraag niet onherroepelijk is beslist, is het verzoek niet-ontvankelijk. -/
@[artikel "3" 2]
def art3_lid2_ontvankelijk (asielaanvraagLoopt : Bool) : Bool := !asielaanvraagLoopt

/-- Art. 3 lid 3: de laatste dag om te beslissen: zes maanden, eenmaal met zes maanden te verlengen. -/
@[artikel "3" 3]
def art3_lid3_uiterlijk (verzoek : Dag) (verlengd : Bool) : Dag :=
  Kalender.maandenLater verzoek (if verlengd then 12 else 6)

/-- Hoe staatloosheid is vastgesteld. -/
@[artikel "4", artikel "5"]
inductive Vaststelling where
  /-- Art. 4: beschikking van de rechtbank. -/
  | beschikking (onherroepelijk : Bool)
  /-- Art. 5: evidente staatloosheid, vastgesteld buiten de rechter om volgens de regels bij AMvB. -/
  | evident
  deriving DecidableEq, Repr

/-- Art. 4 en 5: iemand kan als staatloos worden beschouwd. Een beschikking bindt zolang niet is gebleken dat de
betrokkene een nationaliteit heeft verworven; bij art. 5 staat dat er niet, maar is dezelfde lezing gekozen. -/
@[artikel "4", artikel "5"]
def art4_5_staatloos (v : Option Vaststelling) (nationaliteitVerworven : Bool) : Bool :=
  !nationaliteitVerworven && match v with
    | some (.beschikking o) => o
    | some .evident => true
    | none => false

/-- Zonder vaststelling is niemand staatloos in de zin van deze wet, ook niet wie feitelijk geen nationaliteit heeft. -/
theorem zonderVaststelling (n : Bool) : art4_5_staatloos none n = false := by simp [art4_5_staatloos]

/-- Wat een lopende asielaanvraag met het verzoek doet (art. 3 lid 2–4). -/
@[artikel "3" 2, artikel "3" 4]
inductive Asielgevolg where
  /-- Geen lopende aanvraag: de rechtbank beslist binnen de termijn van lid 3. -/
  | beslissen (uiterlijk : Dag)
  /-- Lid 2: de aanvraag was er al. -/
  | nietOntvankelijk
  /-- Lid 4: de aanvraag kwam later. De rechtbank wacht, en de termijn van lid 3 geldt niet. -/
  | aanhouden
  deriving DecidableEq, Repr

/-- Art. 3 lid 2–4. `lopendeAanvraag`: de dag van een asielaanvraag waarop nog niet onherroepelijk is beslist. -/
@[artikel "3" 2, artikel "3" 3, artikel "3" 4]
def art3_asielgevolg (verzoek : Dag) (lopendeAanvraag : Option Dag) (verlengd : Bool) : Asielgevolg :=
  if !art3_lid2_ontvankelijk (lopendeAanvraag.any fun a => decide (a ≤ verzoek)) then .nietOntvankelijk
  else if lopendeAanvraag.isSome then .aanhouden
  else .beslissen (art3_lid3_uiterlijk verzoek verlengd)

/-- **De volgorde beslist.** Wie eerst asiel vraagt en dan vaststelling van staatloosheid, moet opnieuw beginnen als de asielzaak klaar is. Wie het andersom doet, houdt zijn plaats in de rij. Zonder asielaanvraag is er
binnen zes maanden een uitspraak, of met verlenging binnen een jaar. -/
theorem art3_volgorde (v : Bool) : let dag := Datum.nr ⟨2026, 3, 2⟩
    art3_asielgevolg dag (some (Datum.nr ⟨2026, 3, 1⟩)) v = .nietOntvankelijk ∧ art3_asielgevolg dag (some (Datum.nr ⟨2026, 3, 3⟩)) v = .aanhouden ∧
      art3_asielgevolg dag none false = .beslissen (Datum.nr ⟨2026, 9, 2⟩) ∧ art3_asielgevolg dag none true = .beslissen (Datum.nr ⟨2027, 3, 2⟩) := by cases v <;> decide +kernel

/-- Vragen kan wie er belang bij heeft, hier woont en geen andere zaak heeft lopen. -/
theorem art2_lid1_elkeEis (b w z : Bool) : art2_lid1_kanVerzoeken b w z = true ↔ b = true ∧ w = true ∧ z = false := by cases b <;> cases w <;> cases z <;> decide

/-- **Twijfel is in het voordeel van de verzoeker, maar pas na de rechter.** Blijkt er geen nationaliteit, dan stelt de rechtbank staatloosheid vast; tot die beschikking onherroepelijk is, bindt zij niemand. -/
theorem art2_lid2_bijTwijfel (o : Bool) : art2_lid2_staatloos false = true ∧ art2_lid2_staatloos true = false ∧ art4_5_staatloos (some (.beschikking o)) false = o ∧ art4_5_staatloos (some (.beschikking o)) true = false := by
  cases o <;> decide

end Wetgeving.WetVaststellingsprocedureStaatloosheid
