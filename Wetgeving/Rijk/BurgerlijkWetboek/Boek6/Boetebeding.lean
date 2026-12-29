import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Tekortkoming

/-!
# Burgerlijk Wetboek Boek 6: het boetebeding (art. 6:91–6:94)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

Bedragen in centen. Art. 6:92 en 6:93 zijn aanvullend recht: partijen mogen iets anders afspreken, en dat is hier niet uitgewerkt. Van art. 6:94 lid 1 kunnen zij niet afwijken.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 6:91: een boetebeding: wie tekortschiet, moet een geldsom of een andere prestatie voldoen. Of dat als schadevergoeding of als aansporing is bedoeld, maakt niet uit. -/
@[artikel "6:91"]
def art6_91_boetebeding (bijTekortkoming prestatieVerschuldigd : Bool) : Bool := bijTekortkoming && prestatieVerschuldigd

/-- Art. 6:92 lid 3 en 6:93: wanneer de boete kan worden gevorderd: als de tekortkoming is toe te rekenen, en na een aanmaning "in dezelfde gevallen" als bij schadevergoeding. -/
@[artikel "6:92" 3, artikel "6:93"]
def Tekortkoming.boeteVerschuldigd (t : Tekortkoming) (beding : Bool) (d : Dag) : Bool := beding && t.schadeplichtig d

/-- Art. 6:92 lid 1: naast nakoming van de boete kan de schuldeiser geen nakoming van de verbintenis vorderen. -/
@[artikel "6:92" 1]
def art6_92_lid1_magVorderen (boete nakoming : Bool) : Bool := !(boete && nakoming)

/-- Wat partijen de rechter over een boete vragen. -/
@[artikel "6:94" 1, artikel "6:94" 2]
structure Boeteverzoek where
  /-- Lid 1: de schuldenaar vraagt om matiging. -/
  matigingVerlangd : Bool := false
  /-- Lid 3: partijen spraken af dat de rechter niet mag matigen. -/
  matigingUitgesloten : Bool := false
  /-- Lid 1: het bedrag dat de billijkheid klaarblijkelijk eist; `none` als zij geen matiging eist. -/
  billijkBedrag : Option Nat := none
  /-- Lid 2: de schuldeiser vraagt meer, omdat de billijkheid dat klaarblijkelijk eist. -/
  aanvullingVerlangdEnBillijk : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:94 lid 3: een beding dat van lid 1 afwijkt, is nietig. -/
@[artikel "6:94" 3]
def art6_94_lid3_geldig (wijktAfVanLid1 : Bool) : Bool := !wijktAfVanLid1

/-- Art. 6:92 lid 2 en 6:94: wat de schuldeiser krijgt bij een bedongen `boete` en een wettelijke `schade`. De boete komt in de plaats van de schadevergoeding. De rechter kan matigen, maar niet tot onder de schade, en hij kan
aanvullen; leeskeuze: tot hoogstens de schade. -/
@[artikel "6:92" 2, artikel "6:94" 1, artikel "6:94" 2, artikel "6:94" 3]
def Boeteverzoek.toegekend (v : Boeteverzoek) (boete schade : Nat) : Nat :=
  let gematigd := if v.matigingVerlangd && !(v.matigingUitgesloten && art6_94_lid3_geldig v.matigingUitgesloten) then v.billijkBedrag.elim boete fun b => min boete (max b schade) else boete
  if v.aanvullingVerlangdEnBillijk then max gematigd schade else gematigd

/-- **Overmacht betekent geen boete**, zolang nakomen nog kan. En kan nakomen nog, dan is er zonder verzuim geen boete (art. 6:93), tenzij het tekort al vaststond (art. 6:80). -/
theorem art6_93_geenBoete (t : Tekortkoming) (d : Dag) (b : Bool) (ho : t.onmogelijk = none) (h : t.oorzaak.toerekenbaar = false ∨ (t.inVerzuim d = false ∧ t.vervroeging = none)) :
    t.boeteVerschuldigd b d = false := by
  cases h with
  | inl h => simp [Tekortkoming.boeteVerschuldigd, t.art6_74_overmacht d h ho]
  | inr h => simp [Tekortkoming.boeteVerschuldigd, Tekortkoming.schadeplichtig, ho, h.1, Tekortkoming.vervroegd, h.2]

/-- **De rechter komt nooit onder de werkelijke schade uit, tenzij de boete zelf al lager was, en hij verhoogt niet verder dan de schade.** -/
theorem art6_94_grenzen (v : Boeteverzoek) (b s : Nat) : min b s ≤ v.toegekend b s ∧ v.toegekend b s ≤ max b s := by
  unfold Boeteverzoek.toegekend
  cases v.billijkBedrag <;> dsimp only [Option.elim] <;> repeat' split
  all_goals omega

/-- **"De rechter mag de boete niet matigen" heeft geen effect.** -/
theorem art6_94_lid3_uitsluiten (v : Boeteverzoek) (b s : Nat) : ({ v with matigingUitgesloten := true } : Boeteverzoek).toegekend b s = ({ v with matigingUitgesloten := false } : Boeteverzoek).toegekend b s := by
  simp [Boeteverzoek.toegekend, art6_94_lid3_geldig]

/-- **Een boete van € 10.000 bij € 400 schade kan omlaag tot € 400, maar niet tot € 100**; en zonder verzoek van de schuldenaar blijft zij staan. -/
theorem art6_94_voorbeeld : ({ matigingVerlangd := true, billijkBedrag := some 10000 } : Boeteverzoek).toegekend 1000000 40000 = 40000 ∧
    ({ billijkBedrag := some 10000 } : Boeteverzoek).toegekend 1000000 40000 = 1000000 ∧ ({ aanvullingVerlangdEnBillijk := true } : Boeteverzoek).toegekend 10000 40000 = 40000 ∧
    ({} : Boeteverzoek).toegekend 10000 40000 = 10000 := by decide

/-- **Een inhouding van de borg "als u te laat oplevert" is een boetebeding; de prijs van een extra dienst niet.** Kiest de schuldeiser de boete, dan kan hij geen nakoming meer vragen. -/
theorem art6_91_borg : art6_91_boetebeding true true = true ∧ art6_91_boetebeding false true = false ∧ art6_92_lid1_magVorderen true true = false ∧ art6_92_lid1_magVorderen true false = true := by decide

end Wetgeving.BurgerlijkWetboek
