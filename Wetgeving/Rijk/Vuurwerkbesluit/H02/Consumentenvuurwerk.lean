import Basis.Verwijzing
import Wetgeving.Rijk.Vuurwerkbesluit.H01.Begrippen

/-!
# Vuurwerkbesluit, hoofdstuk 2: verkoop en afsteken; en art. 3B.1

Bron: BWBR0013360, toestand 1 januari 2024 (`BWBR0013360_2024-01-01_0.xml`), geldend op
9 februari 2024. <https://wetten.overheid.nl/BWBR0013360/2024-02-09>

Uitgewerkt: art. 2.3.2–2.3.7 (particulieren), 1.2.4 lid 2 a en b (voorhanden hebben) en
3B.1 lid 1 met 3B.4 (toepassingsvergunning). Art. 2.1.1 staat in `H01/Begrippen.lean`.

Keuzes:
* Een tijdstip is maand, dag, weekdag en minuut in lokale kloktijd. De weekdag volgt uit de
  kalender en is hier een feit; de zondagen van dezelfde week in december worden daaruit berekend.
* "tussen 31 december 18.00 uur en 1 januari 02.00 uur" is halfopen, zoals in de APV.
* "Voorzien" (APV 4:6 lid 3): het besluit regelt het afsteken in de situatie, ook als het in het
  toegestane tijdvak valt. Het tijdvak van art. 2.3.6 is een keuze van de wetgever over de hinder
  op andere tijden. Vuurwerk waarvoor art. 2.3.7 de regel uitschakelt (fop- en schertsvuurwerk)
  is op dit punt niet geregeld.
-/

namespace Wetgeving.Vuurwerkbesluit

/-- Een tijdstip in lokale tijd. -/
structure Moment where
  maand : Nat
  dag : Nat
  /-- 0 = maandag … 6 = zondag. -/
  weekdag : Nat
  /-- Minuten sinds middernacht. -/
  minuut : Nat := 12 * 60
  deriving DecidableEq, Repr

/-- Is de dag met nummer `d` in dezelfde maand een zondag? (35 is een veelvoud van 7 dat groter
is dan elk dagnummer.) -/
def Moment.zondagOp (m : Moment) (d : Nat) : Bool :=
  (m.weekdag + d + 35 - m.dag) % 7 == 6

/-! ## Verkoop -/

/-- Art. 2.3.2 lid 2: de dagen waarop consumentenvuurwerk aan een particulier ter beschikking mag
worden gesteld: 29, 30 en 31 december, maar niet op zondag; valt een van die dagen op zondag,
dan ook 28 december. -/
@[artikel "2.3.2" 2]
def art2_3_2_lid2_verkoopdag (m : Moment) : Bool :=
  m.maand == 12 &&
    (([29, 30, 31].contains m.dag && !m.zondagOp m.dag) ||
      (m.dag == 28 && [29, 30, 31].any m.zondagOp))

/-- Feiten over het ter beschikking stellen aan een particulier. -/
structure Verkoop where
  artikel : PyrotechnischArtikel
  moment : Moment
  /-- Gewicht als onverpakt vuurwerk, in gram (art. 2.3.3). -/
  gewichtGram : Nat
  leeftijdKoper : Nat
  bedrijfsmatig : Bool
  /-- Art. 2.3.4: in een ruimte voor verkoop aan particulieren (art. 4.1046 Bal). -/
  inVerkoopruimte : Bool
  /-- Art. 2.3.5a: met veiligheidsbril, aansteeklont en instructies. -/
  metBrilLontEnInstructies : Bool
  deriving DecidableEq, Repr

/-- Art. 2.3.2 met art. 2.3.7: verboden dag. -/
@[artikel "2.3.2"]
def art2_3_2_verboden (v : Verkoop) : Bool :=
  art1_1_1_consumentenvuurwerk v.artikel && !art1_1_1_fopEnScherts v.artikel &&
    !art2_3_2_lid2_verkoopdag v.moment

/-- Art. 2.3.3 met art. 2.3.7: meer dan 25 kg per levering. -/
@[artikel "2.3.3"]
def art2_3_3_verboden (v : Verkoop) : Bool :=
  art1_1_1_consumentenvuurwerk v.artikel && !art1_1_1_fopEnScherts v.artikel &&
    decide (25000 < v.gewichtGram)

/-- Art. 2.3.4: bedrijfsmatig buiten de verkoopruimte. -/
@[artikel "2.3.4"]
def art2_3_4_verboden (v : Verkoop) : Bool :=
  art1_1_1_consumentenvuurwerk v.artikel && v.bedrijfsmatig && !v.inVerkoopruimte

/-- Art. 2.3.5: minimumleeftijd 12 (F1) of 16 jaar (F2). -/
@[artikel "2.3.5"]
def art2_3_5_minimumleeftijd : Categorie → Nat
  | .f1 => 12
  | _ => 16

@[artikel "2.3.5"]
def art2_3_5_verboden (v : Verkoop) : Bool :=
  art1_1_1_consumentenvuurwerk v.artikel &&
    decide (v.leeftijdKoper < art2_3_5_minimumleeftijd v.artikel.categorie)

/-- Art. 2.3.5a met art. 2.3.7. -/
@[artikel "2.3.5a"]
def art2_3_5a_verboden (v : Verkoop) : Bool :=
  art1_1_1_consumentenvuurwerk v.artikel && !art1_1_1_fopEnScherts v.artikel &&
    !v.metBrilLontEnInstructies

/-- Art. 2.3.2–2.3.5a: de verkoop aan een particulier is verboden. -/
@[artikel "2.3.2"]
def verkoopAanParticulier_verboden (v : Verkoop) : Bool :=
  art2_3_2_verboden v || art2_3_3_verboden v || art2_3_4_verboden v || art2_3_5_verboden v ||
    art2_3_5a_verboden v

/-- Fop- en schertsvuurwerk mag het hele jaar worden verkocht: de dag maakt niet uit (art. 2.3.7). Ander
consumentenvuurwerk mag buiten de verkoopdagen nooit aan een particulier worden verkocht. -/
theorem verkoopAanParticulier_dag (v : Verkoop) (m : Moment)
    (hc : art1_1_1_consumentenvuurwerk v.artikel = true) (hm : art2_3_2_lid2_verkoopdag m = false) :
    verkoopAanParticulier_verboden { v with moment := m } =
      (!art1_1_1_fopEnScherts v.artikel || verkoopAanParticulier_verboden v) := by
  cases hf : art1_1_1_fopEnScherts v.artikel <;>
    simp [verkoopAanParticulier_verboden, art2_3_2_verboden, art2_3_3_verboden, art2_3_4_verboden,
      art2_3_5_verboden, art2_3_5a_verboden, hc, hm, hf]

/-! ## Afsteken -/

/-- Art. 2.3.6: tussen 31 december 18.00 uur en 1 januari 02.00 uur. -/
@[artikel "2.3.6"]
def art2_3_6_tijdvak (m : Moment) : Bool :=
  (m.maand == 12 && m.dag == 31 && decide (18 * 60 ≤ m.minuut)) ||
    (m.maand == 1 && m.dag == 1 && decide (m.minuut < 2 * 60))

/-- Feiten over het tot ontbranding brengen. -/
structure Afsteken where
  artikel : PyrotechnischArtikel
  gebruiker : Gebruiker := {}
  moment : Moment
  uitzondering : Option Art1_1_3_Uitzondering := none
  deriving DecidableEq, Repr

/-- Art. 2.3.6 is op de situatie van toepassing: vuurwerk, anders dan bedrijfsmatig, binnen de
reikwijdte van het besluit, geen fop- en schertsvuurwerk (art. 2.3.7) en geen
onderzoeksinstelling (art. 1.1.5). -/
@[artikel "2.3.6"]
def art2_3_6_vanToepassing (f : Afsteken) : Bool :=
  art1_1_3_vanToepassing f.artikel f.uitzondering && art1_1_1_vuurwerk f.artikel &&
    !f.gebruiker.bedrijfsmatig && !f.gebruiker.onderzoeksinstelling &&
    !art1_1_1_fopEnScherts f.artikel

/-- **Art. 2.3.6**: verboden om buiten het tijdvak vuurwerk af te steken. -/
@[artikel "2.3.6"]
def art2_3_6_verboden (f : Afsteken) : Bool :=
  art2_3_6_vanToepassing f && !art2_3_6_tijdvak f.moment

/-- Art. 3B.1 lid 1 is van toepassing: vuurwerk of een theaterartikel, buiten "de situatie,
bedoeld in artikel 2.3.6" en buiten een onderzoeksinstelling. Die situatie lezen we als:
vuurwerk anders dan bedrijfsmatig tot ontbranding brengen. Art. 2.3.6 noemt alleen vuurwerk, dus
voor theaterartikelen (T1, T2) geldt het vergunningvereiste ook buiten beroep of bedrijf. -/
@[artikel "3B.1" 1]
def art3B_1_lid1_vanToepassing (f : Afsteken) : Bool :=
  art1_1_3_vanToepassing f.artikel f.uitzondering &&
    (f.gebruiker.bedrijfsmatig || !art1_1_1_vuurwerk f.artikel) &&
    !f.gebruiker.onderzoeksinstelling

/-- **Art. 3B.1 lid 1**: verboden zonder toepassingsvergunning. -/
@[artikel "3B.1" 1]
def art3B_1_lid1_verboden (f : Afsteken) : Bool :=
  art3B_1_lid1_vanToepassing f && !f.gebruiker.toepassingsvergunning

/-- Art. 3B.1 lid 3 onder a met art. 3B.4 lid 1: een vergunninghouder heeft toestemming van
gedeputeerde staten nodig, tenzij het om ten hoogste 200 kg consumentenvuurwerk of 20 kg
theaterartikelen gaat; dan volstaat een melding. -/
@[artikel "3B.4" 1]
def art3B_4_lid1_meldingVolstaat (a : PyrotechnischArtikel) (gewichtKg : Nat) : Bool :=
  (art1A_1_3_lid3_b_theatergebruik a.categorie && decide (gewichtKg ≤ 20)) ||
    (art1_1_1_consumentenvuurwerk a && decide (gewichtKg ≤ 200))

/-- **Koppelpunt voor APV 4:6 lid 3.** Het Vuurwerkbesluit voorziet in de situatie: art. 2.3.6
of art. 3B.1 regelt het afsteken. -/
def afsteken_voorziet (f : Afsteken) : Bool :=
  art2_3_6_vanToepassing f || art3B_1_lid1_vanToepassing f

/-! ## Voorhanden hebben -/

/-- Art. 1.2.4 lid 1 en lid 2 onder a en b, met art. 2.3.7: consumentenvuurwerk voorhanden
hebben. Toegestaan is ten hoogste 25 kg: in de verkoop- of afsteekperiode overal, daarbuiten op
een plaats die niet voor het publiek toegankelijk is. (De onderdelen c–e en lid 4 betreffen
professioneel gebruik, opslag en vervoer.) -/
@[artikel "1.2.4" 1]
def art1_2_4_consumentVerboden (a : PyrotechnischArtikel) (m : Moment) (gewichtGram : Nat)
    (publiekToegankelijk : Bool) : Bool :=
  art1_1_1_consumentenvuurwerk a && !art1_1_1_fopEnScherts a &&
    !(decide (gewichtGram ≤ 25000) &&
      (art2_3_2_lid2_verkoopdag m || art2_3_6_tijdvak m || !publiekToegankelijk))

/-! ## Eigenschappen -/

/-- Wat het besluit verbiedt, regelt het ook. -/
theorem afsteken_verboden_voorziet (f : Afsteken)
    (h : (art2_3_6_verboden f || art3B_1_lid1_verboden f) = true) : afsteken_voorziet f = true := by
  simp only [art2_3_6_verboden, art3B_1_lid1_verboden, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h <;> simp [afsteken_voorziet, h.1]

/-- Art. 2.3.6 en 3B.1 zijn nooit tegelijk van toepassing. -/
theorem art2_3_6_art3B_1_uitsluitend (f : Afsteken) :
    (art2_3_6_vanToepassing f && art3B_1_lid1_vanToepassing f) = false := by
  simp only [art2_3_6_vanToepassing, art3B_1_lid1_vanToepassing]
  cases f.gebruiker.bedrijfsmatig <;> cases art1_1_1_vuurwerk f.artikel <;> simp

/-- Fop- en schertsvuurwerk door een particulier: het besluit regelt het tijdstip niet, dus de
APV (4:6) vult aan. -/
theorem fopEnScherts_nietVoorzien (f : Afsteken) (h : art1_1_1_fopEnScherts f.artikel = true)
    (hv : art1_1_1_vuurwerk f.artikel = true) (hb : f.gebruiker.bedrijfsmatig = false) : afsteken_voorziet f = false := by
  simp [afsteken_voorziet, art2_3_6_vanToepassing, art3B_1_lid1_vanToepassing, h, hv, hb]

/-- Niet ingedeeld (illegaal) vuurwerk en een theaterartikel, op 1 december door een particulier:
het besluit voorziet in beide gevallen en verbiedt het afsteken. -/
example :
    let illegaal : Afsteken :=
      { artikel := { categorie := .nietIngedeeld, alsVuurwerkGebruikt := true }
        moment := ⟨12, 1, 4, 1200⟩ }
    let theater : Afsteken := { artikel := { categorie := .t2 }, moment := ⟨12, 1, 4, 1200⟩ }
    (afsteken_voorziet illegaal && art2_3_6_verboden illegaal && afsteken_voorziet theater &&
      art3B_1_lid1_verboden theater) = true := by decide

/-- 31 december 2023 was een zondag: verkoop op 28, 29 en 30 december, niet op 31 december. -/
example :
    (art2_3_2_lid2_verkoopdag ⟨12, 28, 3, 720⟩ && art2_3_2_lid2_verkoopdag ⟨12, 29, 4, 720⟩ &&
      art2_3_2_lid2_verkoopdag ⟨12, 30, 5, 720⟩) = true ∧
    art2_3_2_lid2_verkoopdag ⟨12, 31, 6, 720⟩ = false := by decide

/-- 28 december 2024 (zaterdag) was wél een verkoopdag: 29 december was een zondag. -/
example : art2_3_2_lid2_verkoopdag ⟨12, 28, 5, 720⟩ = true ∧
    art2_3_2_lid2_verkoopdag ⟨12, 29, 6, 720⟩ = false := by decide

end Wetgeving.Vuurwerkbesluit
