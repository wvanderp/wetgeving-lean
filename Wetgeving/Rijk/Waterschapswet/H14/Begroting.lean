import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.Waterschapswet.H04.Vergadering

/-!
# Waterschapswet, hoofdstuk XIV § 1: de begroting (art. 99–102)

Bron: BWBR0005108, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0005108/2026-01-01>

Gedeputeerde staten krijgen de begroting toegezonden, maar hoeven haar nooit goed te keuren: preventief toezicht, zoals art. 203 Gemeentewet kent, is er bij een waterschap niet.
-/

namespace Wetgeving.Waterschapswet

/-- Alle baten en lasten van één jaar, ook de eenmalige, in euro (art. 99 lid 1). -/
@[artikel "99" 1, artikel "99" 3]
structure Begrotingsjaar where
  baten : Nat
  lasten : Nat
  deriving DecidableEq, Repr

/-- Art. 99 lid 3: "in evenwicht". Interpretatiekeuze: de baten dekken de lasten. Dat het structureel en reëel moet, zoals art. 189 Gemeentewet zegt, staat er niet. -/
@[artikel "99" 3]
def Begrotingsjaar.inEvenwicht (b : Begrotingsjaar) : Bool := decide (b.lasten ≤ b.baten)

/-- De begroting met de meerjarenraming (art. 99 en 100). -/
@[artikel "99" 1, artikel "99" 2, artikel "99" 5, artikel "100" 1]
structure Begroting where
  /-- Lid 5: het begrotingsjaar is het kalenderjaar. -/
  jaar : Nat
  dit : Begrotingsjaar
  /-- Art. 100 lid 1: de raming voor ten minste drie volgende jaren. -/
  volgende : List Begrotingsjaar
  /-- Lid 2: het bedrag voor onvoorziene uitgaven. -/
  onvoorzien : Option Nat
  deriving DecidableEq, Repr

/-- Art. 99 lid 3: aannemelijk is dat het evenwicht in de eerstvolgende jaren tot stand is gebracht. Interpretatiekeuze, als bij de Gemeentewet: het laatste jaar van de raming is in evenwicht. -/
@[artikel "99" 3]
def Begroting.herstelAannemelijk (b : Begroting) : Bool := b.volgende.getLast?.any (·.inEvenwicht)

/-- Art. 99 lid 3: mag het algemeen bestuur deze begroting zo vaststellen? -/
@[artikel "99" 3]
def Begroting.evenwichtVoldoet (b : Begroting) : Bool := b.dit.inEvenwicht || b.herstelAannemelijk

/-- Art. 99 lid 2 en 100 lid 1: is het ontwerp compleet? Met toelichting, een post onvoorzien en een raming voor ten minste drie jaren. -/
@[artikel "99" 2, artikel "100" 1]
def Begroting.ontwerpCompleet (b : Begroting) (toelichting : Bool) : Bool := toelichting && b.onvoorzien.isSome && decide (3 ≤ b.volgende.length)

/-- Een tekort nu mag als het laatste jaar van de raming sluit. Twee jaar vooruitkijken is te kort, en zonder post onvoorzien is het ontwerp niet af. -/
theorem begroting_grenzen (t : Bool) : let goed : Begrotingsjaar := ⟨100, 100⟩; let slecht : Begrotingsjaar := ⟨90, 100⟩
    (Begroting.mk 2027 slecht [slecht, slecht, goed] none).evenwichtVoldoet = true ∧ (Begroting.mk 2027 slecht [goed, goed, slecht] none).evenwichtVoldoet = false ∧ (Begroting.mk 2027 goed [slecht] none).evenwichtVoldoet = true ∧
    (Begroting.mk 2027 goed [goed, goed, goed] (some 0)).ontwerpCompleet t = t ∧ (Begroting.mk 2027 goed [goed, goed] (some 5)).ontwerpCompleet true = false ∧ (Begroting.mk 2027 goed [goed, goed, goed] none).ontwerpCompleet true = false := by cases t <;> decide

/-- Art. 99 lid 4: kunnen deze lasten worden genomen? Alleen tot het bedrag op de begroting; een uitzondering voor spoed of met toestemming is er niet. -/
@[artikel "99" 4]
def art99_lid4_magLasten (begroot alGenomen nieuw : Nat) : Bool := decide (alGenomen + nieuw ≤ begroot)

/-- **Ook bij dringende spoed moet eerst de begroting worden gewijzigd.** Dat kan dan wel zonder twee weken wachten (art. 102 lid 2). -/
theorem art99_lid4_grens (b a : Nat) : art99_lid4_magLasten (a + b) a b = true ∧ art99_lid4_magLasten (a + b) a (b + 1) = false := by
  refine ⟨by simp [art99_lid4_magLasten], ?_⟩
  simp only [art99_lid4_magLasten, decide_eq_false_iff_not]; omega

/-- Art. 100 lid 2 en 3, 102 lid 2 en 103 lid 3: beraadslagen kan niet eerder dan twee weken na de openbare kennisgeving; alleen een begrotingswijziging bij dringende spoed kan eerder. -/
@[artikel "100" 2, artikel "100" 3, artikel "102" 2, artikel "103" 3]
def beraadslagingToegestaan (kennisgeving beraadslaging : Dag) (wijzigingMetDringendeSpoed : Bool := false) : Bool := wijzigingMetDringendeSpoed || decide (kennisgeving + weken 2 ≤ beraadslaging)

/-- Art. 101 lid 1: vastgesteld in het jaar vóór het begrotingsjaar. -/
@[artikel "101" 1]
def art101_tijdigVastgesteld (begrotingsjaar : Nat) (vaststelling : Datum) : Bool := vaststelling.jaar + 1 == begrotingsjaar

/-- Art. 101 lid 2: de laatste dag van inzending aan gedeputeerde staten: twee weken na de vaststelling, en in elk geval 30 november. -/
@[artikel "101" 2]
def art101_inzendenUiterlijk (begrotingsjaar : Nat) (vaststelling : Dag) : Dag := min (vaststelling + weken 2) (Datum.nr ⟨begrotingsjaar - 1, 11, 30⟩)

/-- Art. 101 lid 2: op tijd ingezonden. Voor een begrotingswijziging geldt alleen de termijn van twee weken: zij komt pas na 1 december van het jaar ervoor (interpretatiekeuze bij art. 102 lid 2). -/
@[artikel "101" 2, artikel "102" 2]
def art101_tijdigIngezonden (begrotingsjaar : Nat) (vaststelling inzending : Dag) (isWijziging : Bool := false) : Bool :=
  decide (vaststelling ≤ inzending) && if isWijziging then decide (inzending ≤ vaststelling + weken 2) else decide (inzending ≤ art101_inzendenUiterlijk begrotingsjaar vaststelling)

/-- Art. 102 lid 1: wijzigen kan "tot uiterlijk het eind van het desbetreffende begrotingsjaar". -/
@[artikel "102" 1]
def art102_magWijzigen (begrotingsjaar : Nat) (besluit : Datum) : Bool := decide (besluit.nr ≤ Datum.nr ⟨begrotingsjaar, 12, 31⟩)

/-- **De begroting van 2027 moet voor 1 december 2026 bij de provincie zijn**, ook als het algemeen bestuur haar in december nog op tijd mag vaststellen. -/
theorem begroting_termijnen (k : Dag) : let d (m g : Nat) := Datum.nr ⟨2026, m, g⟩
    art101_tijdigVastgesteld 2027 ⟨2026, 12, 31⟩ = true ∧ art101_tijdigVastgesteld 2027 ⟨2027, 1, 1⟩ = false ∧ art101_tijdigIngezonden 2027 (d 11 20) (d 11 30) = true ∧ art101_tijdigIngezonden 2027 (d 11 20) (d 12 1) = false ∧ art101_tijdigIngezonden 2027 (d 11 2) (d 11 16) = true ∧
    art101_tijdigIngezonden 2027 (d 11 2) (d 11 17) = false ∧ art101_tijdigIngezonden 2027 (d 12 10) (d 12 11) = false ∧ art101_tijdigIngezonden 2026 (d 6 1) (d 6 15) true = true ∧ art101_tijdigIngezonden 2026 (d 6 1) (d 6 16) true = false ∧ art101_tijdigIngezonden 2026 (d 6 2) (d 6 1) true = false ∧
    art102_magWijzigen 2026 ⟨2026, 12, 31⟩ = true ∧ art102_magWijzigen 2026 ⟨2027, 1, 1⟩ = false ∧ beraadslagingToegestaan k (k + 14) = true ∧ beraadslagingToegestaan k (k + 13) = false ∧ beraadslagingToegestaan k k true = true := by
  refine ⟨by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, rfl⟩ <;> simp [beraadslagingToegestaan, weken]

end Wetgeving.Waterschapswet
