import Basis.Verwijzing

/-!
# Richtlijn 2014/17/EU: reclame voor woningkrediet (art. 11)

Bron: CELEX 32014L0017, de geconsolideerde tekst van 30 december 2023. <https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:02014L0017-20231230>
-/

namespace Wetgeving.RichtlijnHypothecairKrediet

/-- De standaardinformatie in reclame (art. 11 lid 2). -/
@[artikel "11" 2]
inductive Woningreclamegegeven where
  /-- a -/ | identiteit
  /-- b: dat er een hypotheek of ander zekerheidsrecht op de woning komt. -/ | zekerheid
  /-- c -/ | debetrente
  /-- d -/ | kredietbedrag
  /-- e -/ | jaarlijksKostenpercentage
  /-- f -/ | duur
  /-- g -/ | termijnbedrag
  /-- h -/ | totaal
  /-- i -/ | aantalTermijnen
  /-- j: dat de wisselkoers invloed kan hebben. -/ | wisselkoers
  deriving DecidableEq, Repr

/-- Reclame voor een woningkrediet. -/
@[artikel "11" 1, artikel "11" 2, artikel "11" 3, artikel "11" 4, artikel "11" 5]
structure Woningreclame where
  /-- Lid 1: zij noemt een rentevoet of cijfers over de kosten. -/
  noemtCijfers : Bool := true
  vermeldt : List Woningreclamegegeven
  /-- Lid 2: de onderdelen die "in voorkomend geval" gelden: b, f, g, h, i en j. -/
  vanToepassing : List Woningreclamegegeven := [.zekerheid, .duur, .termijnbedrag, .totaal, .aantalTermijnen]
  /-- Lid 4: een verplichte nevendienst met nog onbekende kosten, en of dat erbij staat. -/
  verplichteNevendienst : Bool := false
  nevendienstVermeld : Bool := false
  /-- Lid 5: goed leesbaar of duidelijk hoorbaar. -/
  leesbaarOfHoorbaar : Bool := true
  /-- Lid 3: een representatief voorbeeld dat steeds wordt gevolgd. -/
  representatiefVoorbeeld : Bool := true
  deriving DecidableEq, Repr

/-- Art. 11 lid 2: deze vier zijn altijd nodig. -/
@[artikel "11" 2]
def Woningreclamegegeven.altijd (g : Woningreclamegegeven) : Bool := [.identiteit, .debetrente, .kredietbedrag, .jaarlijksKostenpercentage].contains g

/-- Art. 11 lid 3: hoort dit gegeven in het voorbeeld? Alles behalve a, b en j. -/
@[artikel "11" 3]
def Woningreclamegegeven.inVoorbeeld (g : Woningreclamegegeven) : Bool := ![.identiteit, .zekerheid, .wisselkoers].contains g

/-- Art. 11 lid 1, 2 en 4: staat de standaardinformatie erin? -/
@[artikel "11" 1, artikel "11" 2, artikel "11" 4]
def Woningreclame.volledig (r : Woningreclame) : Bool :=
  !r.noemtCijfers || ((([.identiteit, .debetrente, .kredietbedrag, .jaarlijksKostenpercentage] : List Woningreclamegegeven) ++ r.vanToepassing).all r.vermeldt.contains && (!r.verplichteNevendienst || r.nevendienstVermeld))

/-- **Het rentepercentage op de bushalte vraagt ook het jaarlijkse kostenpercentage, de looptijd en de naam van de bank.** Bij een lening in Zwitserse franken hoort de waarschuwing over de koers. -/
theorem art11_bushalte : ({ vermeldt := [.debetrente] } : Woningreclame).volledig = false ∧ ({ noemtCijfers := false, vermeldt := [] } : Woningreclame).volledig = true ∧
    (let alles : List Woningreclamegegeven := [.identiteit, .zekerheid, .debetrente, .kredietbedrag, .jaarlijksKostenpercentage, .duur, .termijnbedrag, .totaal, .aantalTermijnen]
     ({ vermeldt := alles } : Woningreclame).volledig = true ∧ ({ vermeldt := alles, vanToepassing := [.wisselkoers] } : Woningreclame).volledig = false ∧ ({ vermeldt := alles, verplichteNevendienst := true } : Woningreclame).volledig = false ∧
     alles.filter (fun g => !g.inVoorbeeld) = [.identiteit, .zekerheid] ∧ alles.filter (·.altijd) = [.identiteit, .debetrente, .kredietbedrag, .jaarlijksKostenpercentage] ∧ alles.all (fun g => !g.altijd || !(({ vermeldt := alles.erase g } : Woningreclame).volledig)) = true) := by decide

end Wetgeving.RichtlijnHypothecairKrediet
