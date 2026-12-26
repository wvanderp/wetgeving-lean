import Wetgeving.Rijk.Kieswet.HJ.Stemming

/-!
# Kieswet, hoofdstuk M en art. N 18–N 21: stemmen per brief

Bron: BWBR0004627, toestand 1 oktober 2026 (zie `HA/Begrippen.lean`). De termijnen staan in `HC/Termijnen.lean`. Welk
identiteitsdocument de kiezer meestuurt, bepaalt een algemene maatregel van bestuur; of het daaraan voldoet, is invoer.
-/

namespace Wetgeving.Kieswet

/-- Art. M 1 en Pa 22: wie een briefstembewijs krijgt: vanzelf wie in de Haagse registratie staat, en voor de Tweede Kamer op
verzoek wie op de dag van de stemming buiten Nederland is. Niet wie al een kiezerspas of volmacht heeft. -/
@[artikel "M 1", artikel "M 4" 2, artikel "Pa 22"]
def art_M1_briefstembewijs (orgaan : Vertegenwoordiging) (haagseRegistratie kiesgerechtigd verzoek
    buitenNederlandOpStemdag : Bool) (v : Verstrekt) : Bool :=
  (haagseRegistratie && !v.volmacht && !v.kiezerspas) ||
    (orgaan == .tweedeKamer && kiesgerechtigd && verzoek && buitenNederlandOpStemdag)

/-- De inhoud van een retourenveloppe (art. M 7 en N 18 lid 1). -/
@[artikel "M 7", artikel "N 18" 1]
structure Retourenveloppe where
  /-- Onder a. -/
  bewijsEcht : Bool := true
  /-- Onder b: het nummer staat in het uittreksel van ongeldige briefstembewijzen. -/
  nummerOngeldig : Bool := false
  /-- Onder c: met dit nummer is al eerder een bewijs ontvangen. -/
  eerderOntvangen : Bool := false
  /-- Onder d: het document was geldig op de dag van de kandidaatstelling. -/
  documentGeldigOpKandidaatstelling : Bool := true
  /-- Onder e: de verklaring is getekend en de handtekening klopt met het document. -/
  verklaringGetekend : Bool := true
  /-- Onder f: zo'n verklaring is nodig (art. M 7 lid 4). -/
  openbareDienst : Bool := false
  verklaringOpenbareDienst : Bool := false
  /-- Lid 3 onder a: alle bescheiden zitten in de enveloppe, eventueel bij het stembiljet (lid 2). -/
  volledig : Bool := true
  /-- Lid 3 onder c: evenveel bewijzen als stembiljetten, en alle bewijzen voldoen. -/
  aantallenKloppen : Bool := true
  deriving DecidableEq, Repr

/-- Art. N 18 lid 1 en 3: telt de stem mee? Zo niet, dan legt het bureau de enveloppe terzijde. -/
@[artikel "N 18" 1, artikel "N 18" 3, artikel "N 20" 1]
def art_N18_toegelaten (r : Retourenveloppe) : Bool :=
  r.volledig && r.bewijsEcht && !r.nummerOngeldig && !r.eerderOntvangen && r.documentGeldigOpKandidaatstelling &&
    r.verklaringGetekend && (!r.openbareDienst || r.verklaringOpenbareDienst) && r.aantallenKloppen

/-- Art. M 8 en M 9 lid 1: is de enveloppe op tijd binnen, op `dag` en `minuut` Nederlandse tijd? Per post moet zij ook
gefrankeerd zijn (art. M 8 lid 2 en 3). -/
@[artikel "M 8", artikel "M 9"]
def art_M8_M9_opTijd (viaVertegenwoordiging perPost gefrankeerd : Bool) (v : Verkiezingsdagen) (dag : Dag)
    (minuut : Nat) : Bool :=
  let (t, grens) := art_M8_M9_retourTot viaVertegenwoordiging
  (!perPost || gefrankeerd) &&
    (decide (dag < t.dag v) || (dag == t.dag v && decide (minuut ≤ grens)))

/-- Art. M 6a: het logo komt op het stembiljet als het van elke groepering in de aanduiding is geregistreerd; ontbreekt er bij
een samengevoegde aanduiding een, dan komt er geen enkel logo. -/
@[artikel "M 6a"]
def art_M6a_logo (geregistreerd : List Bool) : Bool := !geregistreerd.isEmpty && geregistreerd.all id

/-- Art. M 10 onder b en N 36 onder c: de uren gelden in Aruba, Curaçao en Sint Maarten naar plaatselijke tijd. `verschil` is
het aantal uren dat Nederland voorloopt. -/
@[artikel "M 10", artikel "N 36"]
def art_M10_nederlandseMinuut (plaatselijk verschil : Nat) : Nat := plaatselijk + uur verschil

-- De raad van 2026 als kalender: om drie uur op de dag van de stemming is het nog op tijd, een minuut later niet.
example : art_M8_M9_opTijd false false false raad2026 (Datum.nr ⟨2026, 3, 18⟩) (uur 15) = true ∧
    art_M8_M9_opTijd false false false raad2026 (Datum.nr ⟨2026, 3, 18⟩) (uur 15 1) = false ∧
    art_M8_M9_opTijd true false false raad2026 (Datum.nr ⟨2026, 3, 23⟩) (uur 17) = true := by decide

end Wetgeving.Kieswet
