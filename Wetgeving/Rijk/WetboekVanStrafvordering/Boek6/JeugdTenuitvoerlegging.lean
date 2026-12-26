import Wetgeving.Rijk.WetboekVanStrafvordering.Boek6.Algemeen

/-!
# Wetboek van Strafvordering, Boek 6: jeugd (art. 6:2:22 en 6:6:28–6:6:37)

De plaatsing in een inrichting voor jeugdigen (PIJ) zelf staat in art. 77s Sr, de gedragsmaatregel in art. 77w Sr.

Bron: BWBR0001903, toestand van 1 juli 2026. Een jaar is 360 dagen (`jaar` van het Wetboek van Strafrecht).
-/

namespace Wetgeving.WetboekVanStrafvordering

open Wetgeving.WetboekVanStrafrecht (jaar maand)

/-! ## Plaatsing in een inrichting voor jeugdigen (art. 6:2:22 en 6:6:31–6:6:33) -/

/-- Een PIJ-maatregel met zijn verlengingen in dagen (art. 6:2:22 en 6:6:31). -/
@[artikel "6:2:22" 1, artikel "6:6:31" 1, artikel "6:6:31" 2, artikel "6:6:31" 3]
structure PijMaatregel where
  /-- De verlengingen van de rechter, elk hoogstens twee jaar. -/
  verlengingen : List Nat := []
  /-- Art. 6:6:31 lid 3: opgelegd voor een misdrijf tegen het lichaam van personen, en voldaan aan art. 77s lid 1 onder b en c Sr. -/
  misdrijfTegenLichaam : Bool := false
  /-- Art. 6:2:22 lid 2: dagen waarin de termijn stilstond. -/
  stilstand : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 6:2:22 lid 2: de termijn staat stil bij andere detentie, na een week ongeoorloofde afwezigheid, en tijdens de voorwaardelijke beëindiging. -/
@[artikel "6:2:22" 2]
def art6_2_22_staatStil (andereDetentie : Bool) (dagenWeg : Nat) (voorwaardelijkGeeindigd : Bool) : Bool :=
  andereDetentie || decide (7 < dagenWeg) || voorwaardelijkGeeindigd

/-- De maatregel loopt na twee jaar en de verlengingen voorwaardelijk af, als de zeven jaar niet in zicht komt. -/
def PijMaatregel.gevraagdeDuur (p : PijMaatregel) : Nat := jaar 2 + p.verlengingen.sum

/-- **Art. 6:2:22 lid 1 en 6:6:31 lid 1–3: is deze reeks verlengingen toegestaan?** Elk hoogstens twee jaar, samen met de eerste twee jaar hoogstens zeven, en
alleen bij een misdrijf tegen het lichaam. -/
@[artikel "6:6:31" 1, artikel "6:6:31" 2, artikel "6:6:31" 3]
def PijMaatregel.toegestaan (p : PijMaatregel) : Bool :=
  p.verlengingen.isEmpty ||
    (p.misdrijfTegenLichaam && p.verlengingen.all (fun v => decide (v ≤ jaar 2)) && decide (p.gevraagdeDuur ≤ jaar 7))

/-- Wanneer de maatregel voorwaardelijk eindigt, in dagen na het onherroepelijk worden: na twee jaar en de verlengingen, maar in elk geval een jaar voor de
maximale duur (art. 6:6:31 lid 2). -/
@[artikel "6:2:22" 1, artikel "6:2:22" 2, artikel "6:6:31" 2]
def PijMaatregel.voorwaardelijkEinde (p : PijMaatregel) : Nat := min p.gevraagdeDuur (jaar 6) + p.stilstand

/-- **Hoogstens zes jaar achter gesloten deuren.** Ook bij zeven jaar begint na zes jaar de voorwaardelijke beëindiging. -/
theorem PijMaatregel.hoogstensZesJaar (p : PijMaatregel) (h : p.stilstand = 0) : p.voorwaardelijkEinde ≤ jaar 6 := by
  simp only [PijMaatregel.voorwaardelijkEinde, h, Nat.add_zero]; exact Nat.min_le_right _ _

/-- Zonder geweld- of zedenmisdrijf is verlengen niet mogelijk: dan altijd na twee jaar voorwaardelijk vrij. -/
theorem PijMaatregel.zonderGeweld (p : PijMaatregel) (h : p.misdrijfTegenLichaam = false) (t : p.toegestaan = true) (s : p.stilstand = 0) :
    p.voorwaardelijkEinde = jaar 2 := by
  simp only [PijMaatregel.toegestaan, h, Bool.false_and, Bool.or_false, List.isEmpty_iff] at t
  simp only [PijMaatregel.voorwaardelijkEinde, PijMaatregel.gevraagdeDuur, t, s, List.sum_nil]
  decide

/-- Art. 6:2:22 lid 1 en 3: de maatregel vervalt bij een nieuwe PIJ of tbs; de minister kan altijd eerder beëindigen, na advies. -/
@[artikel "6:2:22" 1, artikel "6:2:22" 3]
def art6_2_22_vervalt (nieuwePijOfTbsOnherroepelijk ministerBeeindigt : Bool) : Bool := nieuwePijOfTbsOnherroepelijk || ministerBeeindigt

/-- Art. 6:6:31 lid 1 en 4–7: de vordering tussen twee en een maand voor het voorwaardelijke einde, met advies van de inrichting (tenzij de jeugdige niet
meewerkt), voor de meervoudige kamer. -/
@[artikel "6:6:31" 1, artikel "6:6:31" 4, artikel "6:6:31" 5, artikel "6:6:31" 6, artikel "6:6:31" 7, artikel "6:6:32" 1, artikel "6:6:36" 1]
def jeugdvorderingOpTijd (einde ingediend : Dag) : Bool := decide (ingediend + 30 ≤ einde) && decide (einde ≤ ingediend + 60)

/-- De voorwaardelijke beëindiging (art. 6:6:32). -/
@[artikel "6:6:32" 1, artikel "6:6:32" 2, artikel "6:6:32" 4]
structure VoorwaardelijkePij where
  /-- Totale duur van de voorwaardelijke beëindiging in dagen. -/
  duur : Nat
  terugplaatsingen : List Nat := []
  deriving DecidableEq, Repr

/-- Art. 6:6:32 lid 1–4: hoogstens twee jaar; terugplaatsen hoogstens twee keer, samen hoogstens een jaar en nooit langer dan de voorwaardelijke
beëindiging. -/
@[artikel "6:6:32" 1, artikel "6:6:32" 2, artikel "6:6:32" 3, artikel "6:6:32" 4]
def VoorwaardelijkePij.toegestaan (v : VoorwaardelijkePij) : Bool :=
  decide (v.duur ≤ jaar 2) && decide (v.terugplaatsingen.length ≤ 2) && decide (v.terugplaatsingen.sum ≤ jaar 1) &&
    decide (v.terugplaatsingen.sum ≤ v.duur)

/-- **Met terugplaatsing toch zeven jaar binnen**: zes jaar maatregel en een jaar terug; daarna is het op, tenzij de rechter omzet in tbs. -/
theorem pij_langstVast (p : PijMaatregel) (v : VoorwaardelijkePij) (hs : p.stilstand = 0) (h : v.toegestaan = true) :
    p.voorwaardelijkEinde + v.terugplaatsingen.sum ≤ jaar 7 := by
  have h1 := p.hoogstensZesJaar hs
  have e6 : jaar 6 = 2160 := rfl
  have e7 : jaar 7 = 2520 := rfl
  have e1 : jaar 1 = 360 := rfl
  simp only [VoorwaardelijkePij.toegestaan, Bool.and_eq_true, decide_eq_true_eq] at h
  have h2 := h.1.2
  rw [e1] at h2
  rw [e6] at h1
  rw [e7]
  omega

/-- Art. 6:6:32 lid 5–8: voorwaarden kunnen voor kortere tijd gelden (het slachtoffer kan erover verklaren, `verklaringOverVoorwaarden`); een voorwaardelijke PIJ kan alsnog worden uitgevoerd; een zorgmachtiging beëindigt de
maatregel onvoorwaardelijk. -/
@[artikel "6:6:32" 5, artikel "6:6:32" 6, artikel "6:6:32" 7, artikel "6:6:32" 8]
def art6_6_32_eindigtDoorZorg (zorgmachtiging : Bool) : Bool := zorgmachtiging

/-- Art. 6:6:33: na zeven jaar kan de rechter de PIJ omzetten in tbs met verpleging, als de veiligheid dat eist, voor of tijdens de voorwaardelijke
beëindiging. -/
@[artikel "6:6:33" 1, artikel "6:6:33" 2, artikel "6:6:33" 3, artikel "6:6:33" 4, artikel "6:6:33" 5, artikel "6:6:33" 6]
def PijMaatregel.omzettenInTbs (p : PijMaatregel) (veiligheidEist voorOnvoorwaardelijkEinde : Bool) : Bool :=
  p.toegestaan && p.gevraagdeDuur == jaar 7 && veiligheidEist && voorOnvoorwaardelijkEinde

/-- **Voor een feit van een veertienjarige kan de vrijheidsbeneming zo levenslang duren**: van zeven jaar PIJ naar tbs met verpleging, die bij een misdrijf
tegen het lichaam geen maximum kent (art. 38e Sr). Zonder zo'n misdrijf kan de omzetting nooit. -/
theorem PijMaatregel.omzetting (p : PijMaatregel) (a b : Bool) (h : p.omzettenInTbs a b = true) : p.misdrijfTegenLichaam = true := by
  simp only [PijMaatregel.omzettenInTbs, PijMaatregel.toegestaan, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h.1.1.1 with he | hm
  · have h7 := h.1.1.2
    simp only [PijMaatregel.gevraagdeDuur, List.isEmpty_iff.mp he, List.sum_nil] at h7
    exact absurd h7 (by decide)
  · exact hm.1.1

/-! ## Jeugddetentie en geldboete (art. 6:6:28–6:6:30a) -/

/-- Art. 6:6:28: de rechter kan een jeugdige altijd voorwaardelijk vrijlaten, met hoogstens twee jaar proeftijd. -/
@[artikel "6:6:28" 1, artikel "6:6:28" 2]
def art6_6_28_proeftijd (dagen : Nat) : Bool := decide (dagen ≤ jaar 2)

/-- Art. 6:6:29: wie bij de uitvoering achttien is, kan in plaats van jeugddetentie een volwassenenstraf krijgen. -/
@[artikel "6:6:29"]
def art6_6_29_vervangen (leeftijdBijUitvoering : Nat) (nogGeschikt : Bool) : Bool := decide (18 ≤ leeftijdBijUitvoering) && !nogGeschikt

/-- Art. 6:6:30 lid 4: is deze vervangende detentie toegestaan? Minstens een dag, hoogstens drie maanden, en een dag per volle € 15. -/
@[artikel "6:6:30" 1, artikel "6:6:30" 4]
def art6_6_30_toegestaan (openstaand dagen : Nat) : Bool := decide (1 ≤ dagen) && decide (dagen ≤ min (openstaand / 15) (maand 3))

/-- **Onder € 15 past geen enkele duur**, net als bij gijzeling onder € 25. -/
theorem art6_6_30_onder15 (e d : Nat) (h : e < 15) : art6_6_30_toegestaan e d = false := by
  have h0 : e / 15 = 0 := Nat.div_eq_of_lt h
  simp only [art6_6_30_toegestaan, h0, Nat.zero_min]
  cases d <;> simp

/-- Art. 6:6:30 lid 1–3 en 5: op verzoek een taakstraf in plaats van de boete, alleen tot achttien jaar; daarna eventueel als hechtenis. -/
@[artikel "6:6:30" 1, artikel "6:6:30" 2, artikel "6:6:30" 3, artikel "6:6:30" 5]
def art6_6_30_taakstraf (leeftijd : Nat) (opVerzoek : Bool) : Bool := opVerzoek && decide (leeftijd < 18)

/-- Art. 6:6:30a: gijzeling bij ontneming, tot achttien jaar bij de kinderrechter. -/
@[artikel "6:6:30a" 1, artikel "6:6:30a" 2]
def art6_6_30a_kinderrechter (leeftijd : Nat) : Bool := decide (leeftijd < 18)

/-! ## De gedragsmaatregel (art. 6:6:34–6:6:37) -/

/-- Art. 6:6:34: een andere invulling na advies van de raad voor de kinderbescherming. -/
@[artikel "6:6:34" 1, artikel "6:6:34" 2, artikel "6:6:34" 3]
def art6_6_34_wijzigen (gedragOfOntwikkeling adviesRaad : Bool) : Bool := gedragOfOntwikkeling && adviesRaad

/-- Art. 6:6:35 lid 1 en 2: vervangende jeugddetentie vermindert met wat van de maatregel is uitgevoerd. De tekst schrijft hier geen afronding voor; via lid 2
geldt art. 6:3:10. -/
@[artikel "6:6:35" 1, artikel "6:6:35" 2, artikel "6:6:35" 3]
def art6_6_35_rest (detentie duurMaatregel uitgevoerd : Nat) : Nat := evenredigeRest detentie duurMaatregel uitgevoerd

/-- Art. 6:6:35 lid 4 en 5: tijdelijke opneming: hoogstens vier weken aaneen en hoogstens tweemaal, ook bij verlenging. -/
@[artikel "6:6:35" 4, artikel "6:6:35" 5]
def art6_6_35_opnemingen (weken : List Nat) : Bool := decide (weken.length ≤ 2) && weken.all fun w => decide (w ≤ 4)

/-- Samen nooit meer dan acht weken. -/
theorem art6_6_35_achtWeken (a b : Nat) (h : art6_6_35_opnemingen [a, b] = true) : a + b ≤ 8 := by
  simp only [art6_6_35_opnemingen, List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := h.2.1
  have h2 := h.2.2.1
  omega

/-- Art. 6:6:36: eenmaal verlengen, voor hoogstens de oorspronkelijke tijd; een late vordering alleen bij bijzondere omstandigheden. -/
@[artikel "6:6:36" 1, artikel "6:6:36" 2, artikel "6:6:36" 3, artikel "6:6:36" 4, artikel "6:6:36" 5]
def art6_6_36_verlengen (oorspronkelijk verlenging : Nat) (eerderVerlengd : Bool) : Bool := !eerderVerlengd && decide (verlenging ≤ oorspronkelijk)

/-- Beslissingen van art. 6:6:37. -/
@[artikel "6:6:37" 1]
inductive Jeugdbeslissing where
  | pijVerlengd
  | voorwaardelijkeBeeindigingVerlengd
  | tijdelijkeOpneming
  | gedragsmaatregelVerlengd
  | terugplaatsing
  | omzettingInTbs
  deriving DecidableEq, Repr

/-- Art. 6:6:37, het tweede lid 3 en lid 4: beroep bij het gerechtshof Arnhem-Leeuwarden. **Tegen de tijdelijke opneming van een jeugdige staat geen beroep open.** -/
@[artikel "6:6:37" 1, artikel "6:6:37" 3, artikel "6:6:37" 4]
def Jeugdbeslissing.beroepOpen (b : Jeugdbeslissing) : Bool := b != .tijdelijkeOpneming

/-- Art. 6:6:37, het eerste lid 3, sinds 1 januari 2025: het slachtoffer kan iets zeggen als de rechter een beslissing van lid 1 onder b overweegt en de
voorwaarden inhoudelijk worden besproken. -/
@[artikel "6:6:37" 3]
def Jeugdbeslissing.slachtofferKanVerklaren (b : Jeugdbeslissing) (voorwaardenBesproken : Bool) : Bool :=
  b == .voorwaardelijkeBeeindigingVerlengd && voorwaardenBesproken

/-- **Verlengt de rechter de PIJ-maatregel zelf, dan hoeft hij het slachtoffer niets te vragen.** Lid 3 spreekt van "een verlenging of beëindiging van de
maatregel", maar geldt alleen voor onderdeel b, de verlenging van de voorwaardelijke beëindiging. -/
theorem art6_6_37_alleenOnderdeelB (b : Jeugdbeslissing) (v : Bool) (h : b.slachtofferKanVerklaren v = true) :
    b = .voorwaardelijkeBeeindigingVerlengd := by
  cases b <;> simp_all [Jeugdbeslissing.slachtofferKanVerklaren]

end Wetgeving.WetboekVanStrafvordering
