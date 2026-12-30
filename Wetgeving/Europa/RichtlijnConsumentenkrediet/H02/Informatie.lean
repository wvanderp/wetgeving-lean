import Basis.Verwijzing

/-!
# Richtlijn 2008/48/EG: reclame, precontractuele informatie en jaarlijks kostenpercentage (art. 4, 5, 6 en 19)

Bron: CELEX 32008L0048, de geconsolideerde tekst van 30 december 2023. <https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:02008L0048-20231230>

De richtlijn is op 20 november 2026 ingetrokken door Richtlijn (EU) 2023/2225 (art. 47), maar titel 2A van Boek 7 BW verwijst er nog naar. Alleen wat die titel gebruikt, staat hier.
-/

namespace Wetgeving.RichtlijnConsumentenkrediet

/-- De standaardinformatie in reclame (art. 4 lid 2). -/
@[artikel "4" 2]
inductive Reclamegegeven where
  /-- a: de debetrentevoet, met de kosten die in de totale kosten zitten. -/ | debetrente
  /-- b -/ | kredietbedrag
  /-- c -/ | jaarlijksKostenpercentage
  /-- d -/ | duur
  /-- e: de contante prijs en eventuele voorschotten. -/ | contantePrijs
  /-- f: het totale te betalen bedrag en de termijnbedragen. -/ | totaalEnTermijnen
  deriving DecidableEq, Repr

/-- Reclame voor een kredietovereenkomst (art. 4). -/
@[artikel "4" 1, artikel "4" 2, artikel "4" 3]
structure Reclame where
  /-- Lid 1: zij noemt een rentevoet of cijfers over de kosten. -/
  noemtCijfers : Bool := true
  vermeldt : List Reclamegegeven
  /-- Lid 2: duidelijk, beknopt en opvallend, met een representatief voorbeeld. -/
  duidelijkMetVoorbeeld : Bool := true
  /-- Lid 2 onder d: het krediet heeft een duur; onder e: uitstel van betaling voor een bepaald goed of een bepaalde dienst; onder f: er zijn termijnen. -/
  heeftDuur : Bool := true
  uitstelVoorGoedOfDienst : Bool := false
  heeftTermijnen : Bool := true
  /-- Lid 3: een verplichte nevendienst waarvan de kosten niet vooraf vaststaan, en of dat erbij staat. -/
  verplichteNevendienst : Bool := false
  nevendienstVermeld : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4 lid 2: moet dit gegeven in deze reclame staan? -/
@[artikel "4" 2]
def Reclame.moetNoemen (r : Reclame) : Reclamegegeven → Bool
  | .debetrente | .kredietbedrag | .jaarlijksKostenpercentage => true
  | .duur => r.heeftDuur
  | .contantePrijs => r.uitstelVoorGoedOfDienst
  | .totaalEnTermijnen => r.heeftTermijnen

/-- Art. 4 lid 1–3: voldoet de reclame? `gegevens`: de onderdelen die tellen; voor sommige kredieten zijn dat er minder dan a–f. -/
@[artikel "4" 1, artikel "4" 2, artikel "4" 3]
def Reclame.voldoet (r : Reclame) (gegevens : List Reclamegegeven := [.debetrente, .kredietbedrag, .jaarlijksKostenpercentage, .duur, .contantePrijs, .totaalEnTermijnen]) (metLid3 : Bool := true) : Bool :=
  !r.noemtCijfers || (r.duidelijkMetVoorbeeld && gegevens.all (fun g => !r.moetNoemen g || r.vermeldt.contains g) && (!metLid3 || !r.verplichteNevendienst || r.nevendienstVermeld))

/-- **"Lenen voor maar 5%" zonder meer mag niet; "leen voordelig bij ons" wel.** Wie een cijfer noemt, moet ze allemaal noemen. -/
theorem art4_maarVijfProcent : ({ vermeldt := [.debetrente] } : Reclame).voldoet = false ∧ ({ noemtCijfers := false, vermeldt := [] } : Reclame).voldoet = true ∧ ({ vermeldt := [.debetrente, .kredietbedrag, .jaarlijksKostenpercentage, .duur, .totaalEnTermijnen] } : Reclame).voldoet = true ∧
    ({ vermeldt := [.debetrente, .kredietbedrag, .jaarlijksKostenpercentage, .duur, .totaalEnTermijnen], uitstelVoorGoedOfDienst := true } : Reclame).voldoet = false ∧
    ({ vermeldt := [.debetrente, .kredietbedrag, .jaarlijksKostenpercentage, .duur, .totaalEnTermijnen], verplichteNevendienst := true } : Reclame).voldoet = false ∧
    ({ vermeldt := [.debetrente, .kredietbedrag, .jaarlijksKostenpercentage, .duur, .totaalEnTermijnen], duidelijkMetVoorbeeld := false } : Reclame).voldoet = false := by decide

/-- Art. 5 lid 1: de onderdelen van de precontractuele informatie, naar hun letter. -/
@[artikel "5" 1]
def art5_lid1_onderdelen : List Char := ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i', 'j', 'k', 'l', 'm', 'n', 'o', 'p', 'q', 'r', 's']

/-- Art. 6 lid 1: de onderdelen bij rood staan en bepaalde andere kredieten. c: het totale kredietbedrag; d: de duur; f: het jaarlijkse kostenpercentage; h: dat het bedrag altijd kan worden teruggevraagd; k: de kosten vanaf het sluiten. -/
@[artikel "6" 1]
def art6_lid1_onderdelen : List Char := ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i', 'j', 'k', 'l']

/-! ## Het jaarlijkse kostenpercentage (art. 19 en bijlage I) -/

/-- Betalingen in de ene richting: na hoeveel hele jaren sinds de eerste opneming, en hoeveel. -/
@[artikel "19" 1]
abbrev Stroom := List (Nat × Nat)

/-- De waarde van een stroom bij `x` honderdsten van een procent per jaar, vermenigvuldigd met (10000 + x)^n zodat er geen breuken zijn; `n` is het laatste jaar. -/
@[artikel "19" 1]
def Stroom.waarde (s : Stroom) (x n : Nat) : Nat := (s.map fun (t, b) => b * (10000 + x) ^ (n - t) * 10000 ^ t).sum

/-- Art. 19 lid 1 en bijlage I: is `x` het jaarlijkse kostenpercentage? Dan zijn de opnemingen evenveel waard als de aflossingen met de kosten. Alleen voor hele jaren. -/
@[artikel "19" 1]
def isJkp (opnemingen betalingen : Stroom) (x : Nat) : Bool :=
  let n := ((opnemingen ++ betalingen).map (·.1)).foldl max 0
  opnemingen.waarde x n == betalingen.waarde x n

/-- **Wie € 1.000 leent en na een jaar € 100 en na twee jaar € 1.100 betaalt, betaalt 10%; wie alles na twee jaar betaalt, doet dat met € 1.210.** Kosten vooraf maken een lening duurder dan de rente laat zien: van € 1.000 min € 100 kosten blijft € 900 over, en € 990 na een jaar is dan 10%. -/
theorem art19_tienProcent : isJkp [(0, 100000)] [(1, 10000), (2, 110000)] 1000 = true ∧ isJkp [(0, 100000)] [(2, 121000)] 1000 = true ∧ isJkp [(0, 100000)] [(2, 120000)] 1000 = false ∧
    isJkp [(0, 100000)] [(0, 10000), (1, 99000)] 1000 = true ∧ isJkp [(0, 100000)] [(1, 109000)] 900 = true := by decide +kernel

end Wetgeving.RichtlijnConsumentenkrediet
