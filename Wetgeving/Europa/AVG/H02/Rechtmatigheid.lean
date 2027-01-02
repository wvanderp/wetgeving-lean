import Wetgeving.Europa.AVG.H01.Toepassing
import Wetgeving.Europa.AVG.H02.Bewaren

/-!
# Algemene verordening gegevensbescherming, art. 5, 6 en 9: beginselen en grondslag

Bron: Verordening (EU) 2016/679, Nederlandse tekst (CELEX 32016R0679), opgehaald bij het
Publicatiebureau van de EU. Latere rectificaties zijn niet verwerkt.
<https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:32016R0679>

Of een verwerking "noodzakelijk" is en of belangen zwaarder wegen, zijn oordelen; zij zijn invoer.
-/

namespace Wetgeving.AVG

/-- De voorwaarden waarvan er ten minste één vervuld moet zijn (art. 6 lid 1). -/
@[artikel "6" 1]
inductive Grondslag where
  /-- a -/
  | toestemming (t : Toestemming)
  /-- b: een overeenkomst met de betrokkene, of stappen op zijn verzoek vooraf. -/
  | overeenkomst (noodzakelijk : Bool)
  /-- c: een wettelijke verplichting. Lid 3: zij staat in Unierecht of nationaal recht. -/
  | wettelijkePlicht (noodzakelijk bijRecht : Bool)
  /-- d -/
  | vitaalBelang (noodzakelijk : Bool)
  /-- e: een taak van algemeen belang of openbaar gezag. Lid 3: de grond staat in Unierecht of nationaal recht. -/
  | publiekeTaak (noodzakelijk bijRecht : Bool)
  /-- f. `overheidstaak`: een overheidsinstantie in de uitoefening van haar taken kan zich hierop niet beroepen. -/
  | gerechtvaardigdBelang (noodzakelijk betrokkeneWeegtZwaarder overheidstaak : Bool)
  deriving DecidableEq, Repr

/-- Art. 6 lid 1 en 3: is aan deze voorwaarde voldaan? -/
@[artikel "6" 1, artikel "6" 3]
def Grondslag.geldt : Grondslag → Bool
  | .toestemming t => t.geldig
  | .overeenkomst n | .vitaalBelang n => n
  | .wettelijkePlicht n r | .publiekeTaak n r => n && r
  | .gerechtvaardigdBelang n z o => n && !z && !o

/-- Art. 6 lid 1 en 9: de verwerking is rechtmatig. Bij bijzondere gegevens, zoals over gezondheid of seksueel gedrag, is ook een
uitzondering van art. 9 lid 2 nodig. Geen grondslag genoemd is geen grondslag. -/
@[artikel "6" 1, artikel "9" 1, artikel "9" 2]
def rechtmatig (grondslag : Option Grondslag) (bijzonder uitzonderingArt9 : Bool := false) : Bool :=
  grondslag.any (·.geldt) && (!bijzonder || uitzonderingArt9)

/-- **Wie iets niet mag verwerken, mag het ook niet bewaren.** `magBewaren` en `rechtmatig` stellen dezelfde eisen zolang de gegevens nodig
zijn; daarna valt alleen het bewaren weg. -/
theorem bewaren_alsVerwerken (g : Option Grondslag) (b u n : Bool) :
    magBewaren { persoonsgegeven := true, bijzonder := b, grondslag := g.any (·.geldt), uitzonderingBijzonder := u, nogNoodzakelijk := n } =
      (rechtmatig g b u && n) := by
  simp [magBewaren, rechtmatig]

/-- **Zonder toestemming filmen kan, maar alleen als het nodig is en de ander niet zwaarder weegt.** Voor een overheid in functie geldt deze
weg niet. -/
theorem art6_belang (n z o : Bool) :
    rechtmatig (some (.gerechtvaardigdBelang n z o)) = true ↔ n = true ∧ z = false ∧ o = false := by
  cases n <;> cases z <;> cases o <;> decide

/-- **Een instantie die zegt dat iets "moet" of haar taak is, moet kunnen wijzen op een regel in de wet.** Noodzaak alleen is niet genoeg. -/
theorem art6_lid3_bijRecht (n r : Bool) : (Grondslag.wettelijkePlicht n r).geldt = (n && r) ∧ (Grondslag.publiekeTaak n r).geldt = (n && r) ∧
    (Grondslag.vitaalBelang n).geldt = n := ⟨rfl, rfl, rfl⟩

/-- De beginselen van art. 5 lid 1, per verwerking. `none`: de verwerkingsverantwoordelijke heeft er geen verantwoording over afgelegd. -/
@[artikel "5" 1, artikel "5" 2]
structure Beginselen where
  /-- a: rechtmatig, dus met een grondslag (art. 6 en 9). -/
  rechtmatig : Option Bool := none
  /-- a: behoorlijk en transparant. -/
  transparant : Option Bool := none
  /-- b -/
  doelbinding : Option Bool := none
  /-- c -/
  minimaal : Option Bool := none
  /-- d -/
  juist : Option Bool := none
  /-- e -/
  opslagbeperking : Option Bool := none
  /-- f -/
  beveiligd : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 5 lid 1 en 2: zijn de beginselen nageleefd, zoals de verwerkingsverantwoordelijke moet kunnen aantonen? -/
@[artikel "5" 1, artikel "5" 2]
def Beginselen.aangetoond (b : Beginselen) : Bool :=
  [b.rechtmatig, b.transparant, b.doelbinding, b.minimaal, b.juist, b.opslagbeperking, b.beveiligd].all (· == some true)

/-- **Zwijgen is in strijd met de verordening.** De bewijslast ligt bij wie verwerkt (art. 5 lid 2): één beginsel zonder verantwoording is
genoeg. -/
theorem art5_zwijgen (b : Beginselen) (h : b.rechtmatig = none ∨ b.transparant = none ∨ b.doelbinding = none ∨ b.minimaal = none ∨
    b.juist = none ∨ b.opslagbeperking = none ∨ b.beveiligd = none) : b.aangetoond = false := by
  rcases h with h | h | h | h | h | h | h <;> simp [Beginselen.aangetoond, h]

/-- **Wie alles kan aantonen, voldoet; wie één beginsel schendt, niet.** -/
theorem art5_allesOfNiets : let alles : Beginselen := ⟨some true, some true, some true, some true, some true, some true, some true⟩
    alles.aangetoond = true ∧ { alles with transparant := some false }.aangetoond = false ∧ { alles with doelbinding := some false }.aangetoond = false := by decide

end Wetgeving.AVG
