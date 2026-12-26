import Basis.Verwijzing

/-!
# Richtlijn representatieve vorderingen, art. 4 lid 3, 5, 8 lid 4 en 10: de bevoegde instantie en haar geld

Bron: geconsolideerde tekst van 2 augustus 2026 (CELEX 02020L1828-20260802).
<https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:02020L1828-20260802>
-/

namespace Wetgeving.RichtlijnRepresentatieveVorderingen

/-- De criteria voor een instantie die in andere lidstaten mag procederen (art. 4 lid 3). -/
@[artikel "4" 3]
structure Instantie where
  /-- a: een rechtspersoon volgens het recht van de lidstaat. -/
  rechtspersoon : Bool
  /-- a: aantal maanden openbaar actief voor consumenten vóór het verzoek. -/
  maandenActief : Nat
  /-- b: haar statuten laten een legitiem belang zien bij de regels van bijlage I. -/
  statutairBelang : Bool
  /-- c. -/
  winstoogmerk : Bool
  /-- d: in een insolventieprocedure of insolvent verklaard. -/
  insolvent : Bool
  /-- e: onafhankelijk van handelaren en financiers met een economisch belang bij de vordering. -/
  onafhankelijk : Bool
  /-- e: met procedures die beïnvloeding en belangenconflicten voorkomen. -/
  proceduresTegenInvloed : Bool
  /-- f: maakt openbaar dat zij aan a–e voldoet, met haar financiering, structuur, doel en activiteiten. -/
  openbareInformatie : Bool
  deriving DecidableEq, Repr

/-- Art. 4 lid 3: "indien die instantie voldoet aan elk van de volgende criteria". -/
@[artikel "4" 3]
def Instantie.voldoet (i : Instantie) : Bool :=
  i.rechtspersoon && decide (12 ≤ i.maandenActief) && i.statutairBelang && !i.winstoogmerk && !i.insolvent && i.onafhankelijk &&
    i.proceduresTegenInvloed && i.openbareInformatie

/-- Art. 5 lid 3 en 4: de aanwijzing blijft alleen staan zolang aan elk criterium is voldaan. -/
@[artikel "5" 3, artikel "5" 4]
def Instantie.behoudtStatus (aangewezen : Bool) (i : Instantie) : Bool := aangewezen && i.voldoet

/-- Wie zich door een financier laat sturen, verliest zijn aanwijzing. -/
theorem Instantie.gestuurd_verliest (a : Bool) (i : Instantie) (h : i.onafhankelijk = false) : behoudtStatus a i = false := by
  simp [behoudtStatus, voldoet, h]

/-- Art. 5 lid 1 en 6 lid 3: staat de instantie op de lijst van de Commissie, dan is dat bewijs dat zij mag procederen. De rechter kan alleen
nog nagaan of haar statutaire doel deze vordering toelaat. -/
@[artikel "5" 1, artikel "6" 3]
def art6_lid3_procesbevoegd (opLijst doelLaatToe : Bool) : Bool := opLijst && doelLaatToe

/-- Een derde die de vordering betaalt (art. 10 lid 2 onder b). -/
@[artikel "10" 2]
inductive Financier where
  | geen | onafhankelijk
  /-- Concurrent van de verweerder. -/
  | concurrent
  /-- Afhankelijk van de verweerder. -/
  | afhankelijk
  deriving DecidableEq, Repr

/-- Art. 10 lid 1 en 2: de financiering is toegestaan. De regel geldt voor vorderingen die herstel vragen, zoals schadevergoeding. -/
@[artikel "10" 1, artikel "10" 2]
def art10_toegestaan (vraagtHerstel : Bool) (f : Financier) (beinvloedtBesluiten : Bool) : Bool :=
  !vraagtHerstel || (f != .concurrent && f != .afhankelijk && !beinvloedtBesluiten)

/-- Vraagt de instantie alleen een verbod, dan zegt de richtlijn niets over de financier. -/
theorem art10_alleenHerstel (f : Financier) (b : Bool) : art10_toegestaan false f b = true := rfl

end Wetgeving.RichtlijnRepresentatieveVorderingen
