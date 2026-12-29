import Basis.Verwijzing

/-!
# Besluit vaststelling kosten naheffingsaanslag Nissewaard 2027

Bron: CVDR772620, versie 1, geldig vanaf 1 januari 2027. <https://lokaleregelgeving.overheid.nl/CVDR772620/1>

Bedragen zijn centen.
-/

namespace Wetgeving.NaheffingskostenNissewaard2027

/-- Art. 2 lid 1: de raming voor 2027. -/
@[artikel "2" 1]
structure Raming where
  informatieverwerking : Nat
  afschrijvingEnInterest : Nat
  personeelHandhaving : Nat
  personeelBelastingen : Nat
  overhead : Nat
  deriving DecidableEq, Repr

@[artikel "2" 1]
def art2_lid1_raming : Raming := ⟨11265910, 0, 8994800, 5574100, 7184450⟩

@[artikel "2" 1]
def Raming.totaal (r : Raming) : Nat :=
  r.informatieverwerking + r.afschrijvingEnInterest + r.personeelHandhaving + r.personeelBelastingen + r.overhead

/-- Art. 2 lid 1: de overhead is ten hoogste 50% van de personeelskosten. -/
@[artikel "2" 1]
def Raming.overheadBinnenGrens (r : Raming) : Bool := decide (2 * r.overhead ≤ r.personeelHandhaving + r.personeelBelastingen)

/-- Art. 2 lid 2: het geraamde aantal naheffingsaanslagen. -/
@[artikel "2" 2]
def art2_lid2_aantal : Nat := 6072

/-- Afronden van `a / b` op het dichtstbijzijnde hele getal; de helft gaat omhoog. -/
def rondAf (a b : Nat) : Nat := (2 * a + b) / (2 * b)

/-- Art. 2 lid 3: de kosten per naheffingsaanslag. -/
@[artikel "2" 3]
def art2_lid3_perAanslag : Nat := rondAf art2_lid1_raming.totaal art2_lid2_aantal

/-- Art. 3: het hoogste bedrag dat vanaf 1 januari 2027 in rekening mag worden gebracht (Stcrt. 2026, 26024). -/
@[artikel "3"]
def art3_maximum : Nat := 8430

/-- Art. 1 en 4 lid 1: de geraamde kosten, afgerond op 10 cent, en nooit meer dan het maximum. -/
@[artikel "1", artikel "4" 1]
def art4_kosten : Nat := min (10 * rondAf art2_lid3_perAanslag 10) art3_maximum

/-- **De som klopt**: € 330.192,60 gedeeld door 6072 is € 54,38, afgerond € 54,40. De overhead blijft binnen de helft van de
personeelskosten. -/
theorem art4_somKlopt : art2_lid1_raming.totaal = 33019260 ∧ art2_lid3_perAanslag = 5438 ∧ art4_kosten = 5440 ∧
    art2_lid1_raming.overheadBinnenGrens = true := by decide

/-- **Door de afronding vraagt de gemeente iets meer dan zij raamde.** Bij het geraamde aantal is dat € 124,20 op een heel jaar. -/
theorem art4_afronding : art4_kosten * art2_lid2_aantal = art2_lid1_raming.totaal + 12420 := by decide

/-- **De toelichting rekent niet goed.** Zij neemt de helft van € 144.689 en komt op € 71.844,50. De helft is € 72.344,50; het genoemde bedrag
hoort bij € 143.689. Goed gerekend waren de kosten € 54,50 geweest, een dubbeltje meer. -/
theorem toelichting_overhead :
    14468900 / 2 = 7234450 ∧ 2 * art2_lid1_raming.overhead = 14368900 ∧
      10 * rondAf (rondAf ({ art2_lid1_raming with overhead := 7234450 } : Raming).totaal art2_lid2_aantal) 10 = 5450 := by decide

end Wetgeving.NaheffingskostenNissewaard2027
