import Basis.Verwijzing

/-!
# Auteurswet, art. 1, 10, 12, 16b en 16c: een voordracht opnemen en delen

Bron: BWBR0001886, toestand 1 januari 2026 (`BWBR0001886_2026-01-01_0.xml`). <https://wetten.overheid.nl/BWBR0001886/2026-01-01>
-/

namespace Wetgeving.Auteurswet

/-- Wat er wordt opgenomen (art. 10 lid 1). De opsomming is niet uitputtend: "in het algemeen ieder voortbrengsel". -/
@[artikel "10" 1]
inductive Inhoud where
  /-- 3°: een mondelinge voordracht, zoals een lezing of presentatie. -/
  | voordracht
  /-- 1°, 6°, 9° en 10°: dia's, teksten, tekeningen, foto's en films die in beeld komen. -/
  | getoondWerk
  /-- 2°: een toneelstuk of scenario dat wordt gespeeld. -/
  | toneelwerk
  /-- Geen werk, zoals een ruzie, een gewoon gesprek of het straatbeeld. Of iets een eigen werk is, is een oordeel. -/
  | geenWerk
  deriving DecidableEq, Repr

@[artikel "10" 1]
def Inhoud.beschermd (i : Inhoud) : Bool := i != .geenWerk

/-- Wat iemand met het werk doet (art. 1). -/
@[artikel "1", artikel "12" 1, artikel "12" 4]
inductive Handeling where
  /-- Verveelvoudigen: een opname of kopie maken. -/
  | verveelvoudigen
  /-- Openbaar maken, ook door iets online te zetten (art. 12 lid 1 onder 7°). -/
  | openbaarMaken
  /-- Art. 12 lid 4: laten zien in besloten kring. Dat telt niet als openbaar in de familie- of vriendenkring zonder betaling. -/
  | tonenInKring (familieOfVrienden betaald : Bool)
  deriving DecidableEq, Repr

@[artikel "1", artikel "12" 1, artikel "12" 4]
def Handeling.voorbehouden : Handeling → Bool
  | .verveelvoudigen | .openbaarMaken => true
  | .tonenInKring k b => !(k && !b)

/-- Een kopie voor eigen gebruik (art. 16b lid 1 en 16c lid 1). -/
@[artikel "16b" 1, artikel "16b" 4, artikel "16c" 1, artikel "16c" 7]
structure Privekopie where
  /-- Gemaakt door (of bij art. 16b in opdracht van) een natuurlijke persoon. -/
  natuurlijkePersoon : Bool := true
  /-- "zonder direct of indirect commercieel oogmerk" -/
  nietCommercieel : Bool := true
  /-- "uitsluitend dient tot eigen oefening, studie of gebruik" -/
  uitsluitendEigenGebruik : Bool := true
  /-- Art. 16b: enkele exemplaren. -/
  enkeleExemplaren : Bool := true
  /-- Art. 16b lid 4 en 16c lid 7: afgegeven aan een derde. -/
  afgegeven : Bool := false
  /-- Zelfde leden: afgifte voor een rechterlijke of bestuurlijke procedure mag wel. -/
  voorProcedure : Bool := false
  deriving DecidableEq, Repr

/-- Art. 16b en 16c: is deze kopie toegestaan, ook zoals zij daarna is gebruikt? -/
@[artikel "16b" 1, artikel "16b" 4, artikel "16c" 1, artikel "16c" 7]
def Privekopie.toegestaan (p : Privekopie) : Bool :=
  p.natuurlijkePersoon && p.nietCommercieel && p.uitsluitendEigenGebruik && p.enkeleExemplaren && (!p.afgegeven || p.voorProcedure)

/-- Art. 1 met art. 16b en 16c: maakt dit gebruik inbreuk op het auteursrecht? De andere beperkingen, zoals citeren (art. 15a) en nieuws (art. 16a), zijn hier
niet uitgewerkt: `andereBeperking` zegt of er een geldt. -/
@[artikel "1", artikel "16b" 1, artikel "16c" 1]
def inbreuk (i : Inhoud) (h : Handeling) (toestemmingMaker : Bool) (prive : Option Privekopie := none) (andereBeperking : Bool := false) : Bool :=
  i.beschermd && h.voorbehouden && !toestemmingMaker && !andereBeperking && !(h == .verveelvoudigen && prive.any (·.toegestaan))

/-- **Een presentatie opnemen om thuis terug te kijken mag, haar online zetten niet.** De uitzondering voor eigen gebruik dekt alleen het kopiëren. -/
theorem presentatie_thuisOfOnline (p : Privekopie) : inbreuk .voordracht .verveelvoudigen false (some {}) = false ∧
    inbreuk .voordracht .openbaarMaken false (some p) = true := by
  refine ⟨by decide, by simp [inbreuk, Inhoud.beschermd, Handeling.voorbehouden]⟩

/-- **De opname aan een collega geven maakt haar alsnog onrechtmatig, haar aan de rechter geven niet.** Ook een opname voor het werk valt erbuiten. -/
theorem privekopie_grenzen : ({ afgegeven := true } : Privekopie).toegestaan = false ∧
    ({ afgegeven := true, voorProcedure := true } : Privekopie).toegestaan = true ∧ ({ nietCommercieel := false } : Privekopie).toegestaan = false ∧
    ({ natuurlijkePersoon := false } : Privekopie).toegestaan = false ∧ ({ uitsluitendEigenGebruik := false } : Privekopie).toegestaan = false ∧
    ({ enkeleExemplaren := false } : Privekopie).toegestaan = false := by decide

/-- **Op een scheldpartij rust geen auteursrecht**, wat iemand er ook mee doet. In de vriendenkring een film laten zien mag, zolang niemand betaalt. -/
theorem geenWerk_geenInbreuk (h : Handeling) (t b : Bool) (p : Option Privekopie) : inbreuk .geenWerk h t p b = false ∧
    inbreuk .getoondWerk (.tonenInKring true false) false = false ∧ inbreuk .getoondWerk (.tonenInKring true true) false = true ∧
    inbreuk .getoondWerk (.tonenInKring false false) false = true := by
  refine ⟨by simp [inbreuk, Inhoud.beschermd], by decide, by decide, by decide⟩

/-- **Wie een bedrijfsopname maakt, kan zich niet op eigen gebruik beroepen**, en wie niets aanvoert ook niet. Dan is elke opname van een voordracht inbreuk, tenzij de spreker ja zegt. -/
theorem opnemen_zonderUitzondering : inbreuk .voordracht .verveelvoudigen false = true ∧ inbreuk .voordracht .verveelvoudigen false (some { nietCommercieel := false }) = true ∧
    inbreuk .voordracht .verveelvoudigen true = false ∧ inbreuk .voordracht .verveelvoudigen false (andereBeperking := true) = false := by decide

end Wetgeving.Auteurswet
