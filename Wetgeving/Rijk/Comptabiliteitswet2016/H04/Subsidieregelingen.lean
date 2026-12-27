import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.Subsidies
import Wetgeving.Rijk.Comptabiliteitswet2016.H04.Voorhang

/-!
# Comptabiliteitswet 2016, art. 4.10: elke subsidieregeling heeft een einddatum

Bron: BWBR0039429, toestand van 4 juni 2026.
<https://wetten.overheid.nl/BWBR0039429/2026-06-04>
-/

namespace Wetgeving.Comptabiliteitswet2016

/-- De vormen van een subsidieregeling (art. 4.10 lid 1). -/
@[artikel "4.10" 1]
inductive Regelingsvorm where
  | wet | amvb | ministerieleRegeling
  /-- Bijvoorbeeld een beleidsregel. -/
  | andere
  deriving DecidableEq, Repr

/-- Art. 4.10 lid 1: is het een "subsidieregeling"? De begroting moet haar ook zo noemen. -/
@[artikel "4.10" 1]
def isSubsidieregeling (vorm : Regelingsvorm) (aanspraak : Awb.Art4_21_Aanspraak) (opAanvraag inBegrotingAlsSubsidie : Bool) : Bool := vorm != .andere && opAanvraag && Awb.titel4_2_geldt aanspraak && inBegrotingAlsSubsidie

/-- **Een beleidsregel of een uitkering aan alleen gemeenten hoeft geen einddatum te hebben**: dat is geen subsidieregeling in de zin van deze wet. -/
theorem subsidieregeling_grenzen (v : Regelingsvorm) (a : Awb.Art4_21_Aanspraak) (h : a.alleenPubliekrechtelijkeRechtspersonen = true) (p b : Bool) : isSubsidieregeling v a p b = false ∧ isSubsidieregeling .andere { a with alleenPubliekrechtelijkeRechtspersonen := false } p b = false ∧ isSubsidieregeling .amvb ⟨true, true, false, false, false, false⟩ true true = true ∧
    isSubsidieregeling .amvb ⟨true, true, false, false, false, false⟩ true false = false ∧ isSubsidieregeling .amvb ⟨true, true, false, false, false, false⟩ false true = false := by
  refine ⟨by simp [isSubsidieregeling, Awb.titel4_2_geldt, h], by simp [isSubsidieregeling], by decide, by decide, by decide⟩

/-- Wat er met de regeling gebeurt. -/
@[artikel "4.10" 4, artikel "4.10" 6, artikel "4.10" 7]
inductive Aanleiding where
  | nieuw
  /-- Lid 6: hoofdzakelijk dezelfde voorwaarden en overwegend dezelfde activiteiten als een vervallen regeling. -/
  | opvolger
  /-- Lid 7: het tijdstip van verval wordt gewijzigd. -/
  | andereEinddatum
  deriving DecidableEq, Repr

/-- Een subsidieregeling (art. 4.10 lid 2–7). -/
@[artikel "4.10" 2, artikel "4.10" 3]
structure Subsidieregeling where
  vorm : Regelingsvorm
  aanleiding : Aanleiding
  inwerking : Dag
  vervalt : Option Dag
  /-- Lid 3 onder a: volgens de toelichting schaadt vijf jaar de effectiviteit. -/
  langerToegelicht : Bool := false
  /-- Lid 3 onder b: de Tweede Kamer krijgt tijdens de looptijd een verslag. -/
  verslag : Bool := false
  deriving DecidableEq, Repr

/-- Loopt de regeling langer dan vijf jaar? -/
@[artikel "4.10" 2, artikel "4.10" 3]
def Subsidieregeling.langer (s : Subsidieregeling) : Bool := s.vervalt.any fun d => decide (Kalender.jarenLater s.inwerking 5 < d)

/-- Art. 4.10 lid 2 en 3: is de einddatum in orde? Vijf jaar, of tien met toelichting én verslag. -/
@[artikel "4.10" 2, artikel "4.10" 3]
def Subsidieregeling.einddatumInOrde (s : Subsidieregeling) : Bool :=
  s.vervalt.any fun d => decide (d ≤ Kalender.jarenLater s.inwerking 5) || (decide (d ≤ Kalender.jarenLater s.inwerking 10) && s.langerToegelicht && s.verslag)

/-- Art. 4.10 lid 4, 6 en 7: is voorhang bij de Tweede Kamer nodig? Nooit bij een wet: die gaat al langs de Kamer. -/
@[artikel "4.10" 4, artikel "4.10" 6, artikel "4.10" 7]
def Subsidieregeling.voorhangNodig (s : Subsidieregeling) : Bool := s.vorm != .wet && (s.langer || s.aanleiding != .nieuw)

/-- Art. 4.10 lid 2–7: mag de regeling op deze dag worden vastgesteld? -/
@[artikel "4.10" 2, artikel "4.10" 3, artikel "4.10" 4, artikel "4.10" 5, artikel "4.10" 6, artikel "4.10" 7]
def Subsidieregeling.magVaststellen (s : Subsidieregeling) (voorhang : Option Voorhang) (dag : Dag) : Bool :=
  s.einddatumInOrde && (!s.voorhangNodig || voorhang.any fun v => v.soort == .subsidieregeling && v.magOp dag)

/-- **Een subsidieregeling zonder einddatum kan niet**, in welke vorm ook. -/
theorem subsidie_zonderEinde (v : Regelingsvorm) (a : Aanleiding) (i dag : Dag) (t w : Bool) (h : Option Voorhang) : (Subsidieregeling.mk v a i none t w).magVaststellen h dag = false := by simp [Subsidieregeling.magVaststellen, Subsidieregeling.einddatumInOrde]

/-- **Wie een regeling laat aflopen en meteen opnieuw begint, komt langs de Kamer.** Een nieuwe regeling van vijf jaar niet; één dag langer wel, met uitleg en een verslag. Na tien jaar houdt het op. -/
theorem subsidie_termijnen : let s (a : Aanleiding) (d : Datum) (t v : Bool) : Subsidieregeling := ⟨.ministerieleRegeling, a, Datum.nr ⟨2027, 1, 1⟩, some d.nr, t, v⟩
    (s .nieuw ⟨2032, 1, 1⟩ false false).magVaststellen none 0 = true ∧ (s .nieuw ⟨2032, 1, 2⟩ false false).einddatumInOrde = false ∧ (s .nieuw ⟨2032, 1, 2⟩ true false).einddatumInOrde = false ∧ (s .nieuw ⟨2032, 1, 2⟩ false true).einddatumInOrde = false ∧ (s .nieuw ⟨2032, 1, 2⟩ true true).einddatumInOrde = true ∧
    (s .nieuw ⟨2032, 1, 2⟩ true true).voorhangNodig = true ∧ (s .nieuw ⟨2037, 1, 1⟩ true true).einddatumInOrde = true ∧ (s .nieuw ⟨2037, 1, 2⟩ true true).einddatumInOrde = false ∧ (s .opvolger ⟨2032, 1, 1⟩ false false).magVaststellen none 0 = false ∧ (s .andereEinddatum ⟨2032, 1, 1⟩ false false).voorhangNodig = true := by decide +kernel

/-- Een regeling van tien jaar kan dertig dagen na de melding aan de Kamer worden vastgesteld, niet eerder, en niet op een voorhang die voor iets anders was bedoeld. -/
theorem subsidie_voorgehangen : let s : Subsidieregeling := ⟨.amvb, .nieuw, Datum.nr ⟨2027, 7, 1⟩, some (Datum.nr ⟨2037, 7, 1⟩), true, true⟩; let v (x : Voorhangsoort) : Option Voorhang := some ⟨x, Datum.nr ⟨2027, 3, 1⟩, []⟩
    s.magVaststellen (v .subsidieregeling) (Datum.nr ⟨2027, 3, 31⟩) = true ∧ s.magVaststellen (v .subsidieregeling) (Datum.nr ⟨2027, 3, 30⟩) = false ∧ s.magVaststellen (v .agentschap) (Datum.nr ⟨2027, 3, 31⟩) = false := by decide +kernel

/-- Een wet hoeft nooit te worden voorgehangen; de Eerste Kamer kan bij een subsidieregeling geen uitstel afdwingen, hoeveel senatoren ook vragen stellen. -/
theorem subsidie_wetEnEersteKamer (a : Aanleiding) (i : Dag) (e : Option Dag) (t w : Bool) (k n o : Nat) (b : Option Dag) : (Subsidieregeling.mk .wet a i e t w).voorhangNodig = false ∧ (Voorhang.mk .subsidieregeling k []).telt ⟨.eerste, n, o, b⟩ = false := by
  simp [Subsidieregeling.voorhangNodig, Voorhang.telt, Voorhangsoort.kamers]

/-- Art. 4.10 lid 2, derde zin: een wet zonder einddatum van vóór deze wet moest er binnen twee jaar na 1 januari 2018 een krijgen. Voor een oude amvb of ministeriële regeling geeft het lid geen termijn. -/
@[artikel "4.10" 2]
def oudeRegelingUiterlijk (vorm : Regelingsvorm) (inwerkingCW : Dag) : Option Dag := if vorm = .wet then some (Kalender.jarenLater inwerkingCW 2) else none

/-- **Oude subsidiewetten moesten vóór 2020 een einddatum krijgen; voor oude amvb's en ministeriële regelingen staat er niets.** -/
theorem oudeRegeling_alleenWet (v : Regelingsvorm) (d : Dag) : ((oudeRegelingUiterlijk v d).isSome = true ↔ v = .wet) ∧ oudeRegelingUiterlijk .wet (Datum.nr ⟨2018, 1, 1⟩) = some (Datum.nr ⟨2020, 1, 1⟩) := by
  refine ⟨by cases v <;> simp [oudeRegelingUiterlijk], by decide +kernel⟩

end Wetgeving.Comptabiliteitswet2016
