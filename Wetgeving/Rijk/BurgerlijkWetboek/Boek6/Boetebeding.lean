import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Tekortkoming

/-!
# Burgerlijk Wetboek Boek 6: het boetebeding (art. 6:91–6:94)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

Bedragen in centen. Art. 6:92 en 6:93 zijn aanvullend recht: partijen mogen iets anders afspreken. Daarvan is alleen de boete naast de schadevergoeding (afwijking van art. 6:92 lid 2) uitgewerkt. Van art. 6:94 lid 1 kunnen zij niet afwijken.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 6:91: een boetebeding: wie tekortschiet, moet een geldsom of een andere prestatie voldoen. Of dat als schadevergoeding of als aansporing is bedoeld, maakt niet uit. -/
@[artikel "6:91"]
def art6_91_boetebeding (bijTekortkoming prestatieVerschuldigd : Bool) : Bool := bijTekortkoming && prestatieVerschuldigd

/-- Art. 6:92 lid 3 en 6:93: wanneer de boete kan worden gevorderd: als de tekortkoming is toe te rekenen, en na een aanmaning "in dezelfde gevallen" als bij schadevergoeding.
Is te laat nagekomen, ook al was het één dag, dan blijft de boete op de vertraging verschuldigd, net als de vertragingsschade (`Tekortkoming.heeftSchadevordering`).
`gebrek`: een gebrek waarvoor het beding ook een boete stelt; zij is verschuldigd in dezelfde gevallen als schadevergoeding (`Tekortkoming.heeftSchadevorderingBij`), dus niet als er niet op tijd is geklaagd (art. 6:89). Een onherstelbaar gebrek zonder schade geeft hier geen boete zonder verzuim; daarover zegt art. 6:93 niets uitdrukkelijks. -/
@[artikel "6:92" 3, artikel "6:93"]
def Tekortkoming.boeteVerschuldigd (t : Tekortkoming) (beding : Bool) (d : Dag) (gebrek : Option Prestatiegebrek := none) : Bool :=
  beding && t.heeftSchadevorderingBij gebrek d

/-- Art. 6:92 lid 1: naast nakoming van de boete kan de schuldeiser geen nakoming van de verbintenis vorderen. -/
@[artikel "6:92" 1]
def art6_92_lid1_magVorderen (boete nakoming : Bool) : Bool := !(boete && nakoming)

/-- Wat partijen over het matigen van een boete afspraken. -/
@[artikel "6:94" 1, artikel "6:94" 3]
inductive Matigingsbeding where
  /-- De rechter mag niet matigen. -/
  | uitgesloten
  /-- De rechter mag matigen, maar de schuldeiser krijgt minstens dit bedrag. -/
  | ondergrens (bedrag : Nat)
  deriving DecidableEq, Repr

/-- Art. 6:94 lid 3 met lid 1: wijkt het beding af van lid 1? Daar is de ondergrens de schadevergoeding op grond van de wet, dus een lagere én een hogere ondergrens wijkt af. -/
@[artikel "6:94" 1, artikel "6:94" 3]
def Matigingsbeding.wijktAf (schade : Nat) : Matigingsbeding → Bool
  | .uitgesloten => true
  | .ondergrens bedrag => bedrag != schade

/-- Wat partijen over de boete afspraken en de rechter vragen. -/
@[artikel "6:94" 1, artikel "6:94" 2]
structure Boeteverzoek where
  /-- Lid 1: de schuldenaar vraagt om matiging. -/
  matigingVerlangd : Bool := false
  /-- Lid 3: wat partijen over matiging afspraken; `none`: niets. -/
  matigingsbeding : Option Matigingsbeding := none
  /-- Art. 6:92 lid 2 en 6:94 lid 2: de boete is "bestemd … in de plaats te treden van de schadevergoeding op grond van de wet". Dat is de regel; `false` als partijen een boete naast de schadevergoeding afspraken. -/
  inPlaatsVanSchade : Bool := true
  /-- Lid 1: het bedrag dat de billijkheid klaarblijkelijk eist; `none` als zij geen matiging eist. -/
  billijkBedrag : Option Nat := none
  /-- Lid 2: de aanvullende schadevergoeding die de schuldeiser vraagt en de billijkheid klaarblijkelijk eist; `none` als hij niets vraagt of zij het niet eist. -/
  aanvulling : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 6:94 lid 3: een beding dat van lid 1 afwijkt, is nietig. -/
@[artikel "6:94" 3]
def art6_94_lid3_geldig (wijktAfVanLid1 : Bool) : Bool := !wijktAfVanLid1

/-- Art. 6:94 lid 1 en 3: het minste dat de rechter de schuldeiser na matiging moet toekennen: de schadevergoeding op grond van de wet, want een beding dat daarvan afwijkt, is nietig. `none`: hij mag niet matigen. -/
@[artikel "6:94" 1, artikel "6:94" 3]
def Boeteverzoek.ondergrens (v : Boeteverzoek) (schade : Nat) : Option Nat :=
  match v.matigingsbeding.filter fun b => art6_94_lid3_geldig (b.wijktAf schade) with
  | none => some schade
  | some .uitgesloten => none
  | some (.ondergrens bedrag) => some bedrag

/-- Art. 6:92 lid 2 en 6:94: wat de schuldeiser krijgt bij een bedongen `boete` en een wettelijke `schade`. De boete komt in de plaats van de schadevergoeding. De rechter kan matigen, maar niet tot onder de schade, en hij kan
aanvullen; leeskeuze: tot hoogstens de schade. Is de boete naast de schadevergoeding bedongen, dan krijgt de schuldeiser beide; lid 2 geldt dan niet, en de ondergrens van lid 1 telt de schadevergoeding mee. -/
@[artikel "6:92" 2, artikel "6:94" 1, artikel "6:94" 2, artikel "6:94" 3]
def Boeteverzoek.toegekend (v : Boeteverzoek) (boete schade : Nat) : Nat :=
  let ernaast := if v.inPlaatsVanSchade then 0 else schade
  let gematigd := if v.matigingVerlangd then (v.ondergrens schade).elim boete fun minstens => v.billijkBedrag.elim boete fun b => min boete (max b (minstens - ernaast)) else boete
  if v.inPlaatsVanSchade then v.aanvulling.elim gematigd fun a => min (gematigd + a) (max gematigd schade) else gematigd + ernaast

/-- **Overmacht betekent geen boete**, zolang nakomen nog kan. En kan nakomen nog, dan is er geen boete zolang er geen dag van verzuim is geweest (art. 6:93), de dag van levering meegerekend, tenzij het tekort al vaststond (art. 6:80). -/
theorem art6_93_geenBoete (t : Tekortkoming) (d : Dag) (b : Bool) (ho : t.onmogelijk = none) (h : t.oorzaak.toerekenbaar = false ∨ ((∀ e ≤ d, t.zonderLevering.inVerzuim e = false) ∧ t.vervroeging = none)) :
    t.boeteVerschuldigd b d = false := by
  have hp : t.nagekomen.elim d (min d) ≤ d := by
    cases t.nagekomen with
    | none => exact Nat.le_refl d
    | some n => exact Nat.min_le_left d n
  have hs : t.schadeplichtig d = false := by
    cases h with
    | inl h => exact t.art6_74_overmacht d h ho
    | inr h => simp [Tekortkoming.schadeplichtig, ho, t.inVerzuim_zonderLevering d, h.1 d (Nat.le_refl d), Tekortkoming.vervroegd, h.2]
  have hv : t.zonderLevering.vertragingsdagen (t.nagekomen.elim d (min d) + 1) = 0 := by
    refine t.zonderLevering.art6_85_geenDagen _ fun e he => ?_
    cases h with
    | inl h => simp [Tekortkoming.inVerzuim, Tekortkoming.verzuimLoopt, Tekortkoming.zonderLevering, h]
    | inr h => exact ⟨h.1 e (Nat.le_trans he hp), by simp [Tekortkoming.vervroegd, Tekortkoming.zonderLevering, h.2]⟩
  simp [Tekortkoming.boeteVerschuldigd, Tekortkoming.heeftSchadevorderingBij, Tekortkoming.heeftSchadevordering, hs, hv]

/-- **Wie te laat levert, ontkomt niet aan de boete door alsnog te leveren** (art. 6:92 lid 3 en 6:93), ook niet na één dag en ook niet als het tekort al vooraf vaststond (art. 6:80). Leverdag was dag 10. Bij levering op dag 10, bij overmacht of zonder boetebeding is er geen boete. -/
theorem art6_93_teLaatGeleverd : let t (geleverd : Dag) : Tekortkoming := { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.termijn 10], nagekomen := some geleverd }
    [10, 11, 15, 20].map ((t 15).boeteVerschuldigd true) = [false, true, true, true] ∧ (t 11).boeteVerschuldigd true 20 = true ∧ (t 10).boeteVerschuldigd true 20 = false ∧ (t 15).boeteVerschuldigd false 20 = false ∧
    ({ t 15 with oorzaak := {} } : Tekortkoming).boeteVerschuldigd true 20 = false ∧ ({ t 15 with gronden := [], vervroeging := some (.vaststaand 5) } : Tekortkoming).boeteVerschuldigd true 20 = true ∧
    ({ t 15 with gronden := [] } : Tekortkoming).boeteVerschuldigd true 20 = false := by decide

/-- **Een boete op ondeugdelijk werk is zonder aanmaning verschuldigd voor schade die herstel niet wegneemt** (art. 6:93 met 6:74 lid 2). Is alleen het werk zelf gebrekkig, dan pas als de schuldenaar in verzuim is, hier vanaf dag 21. -/
theorem art6_93_gebrek : let t : Tekortkoming := { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.ingebrekestelling (.aanmaning .schriftelijk ⟨some 12, 12, false, none⟩ 20 true)] }
    let lek (blijvend : Nat) : Prestatiegebrek := { geleverd := 10, blijvendeSchade := blijvend, herstelbareSchade := 200, hadMoetenOntdekken := 11, bekwameDagen := 14, protest := some 12 }
    [9, 15].map (t.boeteVerschuldigd true · (some (lek 1))) = [false, true] ∧ [15, 20, 21].map (t.boeteVerschuldigd true · (some (lek 0))) = [false, false, true] ∧
    t.boeteVerschuldigd true 15 = false ∧ t.boeteVerschuldigd false 15 (some (lek 1)) = false := by decide

/-- **Wie niet over het gebrek klaagt, kan er ook geen boete voor vragen** (art. 6:89 en 6:93). De termijn liep tot en met dag 10, klagen kon tot en met dag 25. De boete op te late levering blijft wel. -/
theorem art6_93_nietGeklaagd : let t : Tekortkoming := { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.termijn 10] }
    let lek (geleverd : Dag) (protest : Option Dag) : Prestatiegebrek := { geleverd, herstelbareSchade := 200, hadMoetenOntdekken := 11, bekwameDagen := 14, protest }
    t.boeteVerschuldigd true 26 (some (lek 10 none)) = false ∧ t.boeteVerschuldigd true 26 (some (lek 10 (some 25))) = true ∧ t.boeteVerschuldigd true 26 (some (lek 10 (some 26))) = false ∧ t.boeteVerschuldigd true 26 (some (lek 11 none)) = true := by decide

/-- **Geen afspraak over matiging heeft effect**: niet dat de rechter niet mag matigen, en ook niet een lagere of hogere ondergrens. -/
theorem art6_94_lid3_ondergrens (v : Boeteverzoek) (s : Nat) : v.ondergrens s = some s := by
  unfold Boeteverzoek.ondergrens
  cases v.matigingsbeding with
  | none => rfl
  | some m =>
    cases m with
    | uitgesloten => rfl
    | ondergrens g => by_cases h : g = s <;> simp [Option.filter, Matigingsbeding.wijktAf, art6_94_lid3_geldig, h]

/-- **De rechter komt nooit onder de werkelijke schade uit, tenzij de boete zelf al lager was, en hij verhoogt niet verder dan de schade.** Komt de boete naast de schadevergoeding, dan krijgt de schuldeiser altijd minstens de schade en hoogstens beide. -/
theorem art6_94_grenzen (v : Boeteverzoek) (b s : Nat) : (v.inPlaatsVanSchade = true → min b s ≤ v.toegekend b s ∧ v.toegekend b s ≤ max b s) ∧
    (v.inPlaatsVanSchade = false → s ≤ v.toegekend b s ∧ v.toegekend b s ≤ b + s) := by
  unfold Boeteverzoek.toegekend
  rw [art6_94_lid3_ondergrens]
  constructor <;> intro h <;> simp only [h, ite_true, Bool.false_eq_true, ite_false] <;> cases v.billijkBedrag <;> cases v.aanvulling <;> dsimp only [Option.elim] <;> repeat' split
  all_goals omega

/-- **"De rechter mag de boete niet matigen" heeft geen effect**, en een andere afspraak over matiging ook niet. -/
theorem art6_94_lid3_uitsluiten (v : Boeteverzoek) (m : Matigingsbeding) (b s : Nat) : ({ v with matigingsbeding := some m } : Boeteverzoek).toegekend b s = ({ v with matigingsbeding := none } : Boeteverzoek).toegekend b s := by
  simp [Boeteverzoek.toegekend, art6_94_lid3_ondergrens]

/-- **Is de boete naast de schadevergoeding afgesproken, dan kan de rechter haar niet op grond van lid 2 aanvullen**: de schuldeiser krijgt de schade al vergoed. Matigen kan wel, zelfs tot nihil, want de schadevergoeding blijft over. -/
theorem art6_94_lid2_boeteErnaast : let v : Boeteverzoek := { inPlaatsVanSchade := false }
    v.toegekend 10000 40000 = 50000 ∧ ({ v with aanvulling := some 10000 } : Boeteverzoek).toegekend 10000 40000 = 50000 ∧
    ({ v with matigingVerlangd := true, billijkBedrag := some 0 } : Boeteverzoek).toegekend 10000 40000 = 40000 ∧ ({ v with matigingVerlangd := true, billijkBedrag := some 3000 } : Boeteverzoek).toegekend 10000 40000 = 43000 := by decide

/-- **Een boete van € 10.000 bij € 400 schade kan omlaag tot € 400, maar niet tot € 100**; en zonder verzoek van de schuldenaar blijft zij staan. -/
theorem art6_94_voorbeeld : ({ matigingVerlangd := true, billijkBedrag := some 10000 } : Boeteverzoek).toegekend 1000000 40000 = 40000 ∧
    ({ billijkBedrag := some 10000 } : Boeteverzoek).toegekend 1000000 40000 = 1000000 ∧ ({ aanvulling := some 10000 } : Boeteverzoek).toegekend 10000 40000 = 20000 ∧ ({ aanvulling := some 50000 } : Boeteverzoek).toegekend 10000 40000 = 40000 ∧
    ({} : Boeteverzoek).toegekend 10000 40000 = 10000 := by decide

/-- **Een inhouding van de borg "als u te laat oplevert" is een boetebeding; de prijs van een extra dienst niet.** Kiest de schuldeiser de boete, dan kan hij geen nakoming meer vragen. -/
theorem art6_91_borg : art6_91_boetebeding true true = true ∧ art6_91_boetebeding false true = false ∧ art6_92_lid1_magVorderen true true = false ∧ art6_92_lid1_magVorderen true false = true := by decide

end Wetgeving.BurgerlijkWetboek
