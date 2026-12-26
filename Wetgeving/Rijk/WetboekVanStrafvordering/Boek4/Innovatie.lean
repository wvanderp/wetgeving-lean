import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.BijzondereOpsporing
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Terechtzitting
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Uitspraak
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek3.HogerBeroep

/-!
# Wetboek van Strafvordering, Boek 4, titel X: innovatie van verschillende onderwerpen (art. 553–575)

Bepalingen vooruitlopend op het nieuwe wetboek; zij gelden tot dat in werking treedt (art. I van Stb. 2026, 49). Titel XI (wederzijdse erkenning) heeft geen
geldende artikelen meer.

Op 1 juli 2026 vervielen art. 559, 562, 564, 566 en 568: een opname van de zitting met een verkort proces-verbaal in plaats van een volledig. Hun inhoud staat
nergens anders in de wet. Van elke zitting is dus weer een gewoon proces-verbaal nodig (art. 326–327a). Voor zittingen van voor die dag geeft de
wijzigingswet geen overgangsrecht.

Bron: BWBR0001903, toestand van 1 juli 2026. Tijden in dagen.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-! ## Prejudiciële vragen (art. 553–555) -/

/-- Art. 553: een vraag aan de Hoge Raad: nodig voor de beslissing, met zaaksoverstijgend belang, na horen van partijen. -/
@[artikel "553" 1, artikel "553" 2, artikel "553" 3, artikel "553" 4]
def art553_stellen (nodigVoorBeslissing zaaksoverstijgendBelang partijenGehoord gemotiveerd : Bool) : Bool :=
  nodigVoorBeslissing && zaaksoverstijgendBelang && partijenGehoord && gemotiveerd

/-- Art. 554 en 555 lid 1–4: de Hoge Raad kan afzien als de vraag zich niet leent of te weinig gewicht heeft; anders volgen opmerkingen, conclusie en
antwoord, ook als dat voor de zaak niet meer nodig is. -/
@[artikel "554" 1, artikel "554" 2, artikel "554" 3, artikel "554" 4, artikel "554" 5, artikel "555" 1, artikel "555" 2, artikel "555" 3, artikel "555" 4]
def art555_beantwoorden (leentZich voldoendeGewicht : Bool) : Bool := leentZich && voldoendeGewicht

/-- Art. 555 lid 5: de rechter die vroeg, is aan het antwoord gebonden, tenzij hij het niet meer nodig heeft. -/
@[artikel "555" 5]
def art555_gebonden (nogNodig partijenGehoord : Bool) : Bool := nogNodig && partijenGehoord

/-! ## Gegevens na inbeslagneming (art. 556–558) -/

/-- Een bevel om nagekomen berichten op een inbeslaggenomen telefoon of computer te lezen (art. 556 en 557). -/
@[artikel "556" 1, artikel "556" 2, artikel "556" 3, artikel "557" 1, artikel "557" 2, artikel "557" 3]
structure Nabericht where
  /-- Heterdaad, of verdenking van een misdrijf van art. 67 lid 1. -/
  heterdaadOfArt67 : Bool
  machtigingRC : Bool
  /-- Het onderzoek vordert dit dringend (lid 2 en 3). -/
  dringend : Bool
  /-- Dagen tussen inbeslagneming en bevel. -/
  bevelNa : Nat
  /-- De periode na de inbeslagneming waarvan de berichten worden gelezen. -/
  periode : Nat
  /-- De verlengingen, elk in dagen. -/
  verlengingen : List Nat := []
  deriving DecidableEq, Repr

/-- Art. 556 lid 1–3 en 557 lid 1–3: drie dagen met een gewoon belang en een bevel binnen drie dagen; tot drie maanden als het dringend is, telkens te
verlengen tot samen zes maanden. Maand als dertig dagen. -/
@[artikel "556" 1, artikel "556" 2, artikel "556" 3, artikel "557" 1, artikel "557" 2, artikel "557" 3]
def Nabericht.toegestaan (b : Nabericht) : Bool :=
  b.heterdaadOfArt67 && b.machtigingRC &&
    ((decide (b.bevelNa ≤ 3) && decide (b.periode ≤ 3) && b.verlengingen.isEmpty) ||
      (b.dringend && decide (b.periode ≤ art136_maand 3) && b.verlengingen.all (fun d => decide (d ≤ art136_maand 3)) &&
        decide (b.periode + b.verlengingen.sum ≤ art136_maand 6)))

/-- **Berichten op een beslagen telefoon mogen hoogstens 180 dagen worden meegelezen.** -/
theorem art556_maximum (b : Nabericht) (h : b.toegestaan = true) : b.periode + b.verlengingen.sum ≤ 180 := by
  have e6 : art136_maand 6 = 180 := rfl
  simp only [Nabericht.toegestaan, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, e6] at h
  rcases h.2 with ⟨⟨_, h1⟩, h2⟩ | ⟨_, h3⟩
  · rw [List.isEmpty_iff.mp h2]; simp only [List.sum_nil]; omega
  · exact h3

/-- Art. 556 lid 4–8 en 557 lid 4–5: schriftelijk, mondeling alleen bij dringende noodzaak en binnen drie dagen op schrift; eindigt met het beslag. Elders
opgeslagen gegevens alleen voor zover de gebruiker er met toestemming bij kan. -/
@[artikel "556" 4, artikel "556" 5, artikel "556" 6, artikel "556" 7, artikel "556" 8, artikel "557" 4, artikel "557" 5]
def art556_geldig (schriftelijk dringendeNoodzaak : Bool) (opSchriftNa : Nat) (beslagBeeindigd : Bool) : Bool :=
  (schriftelijk || (dringendeNoodzaak && decide (opSchriftNa ≤ 3))) && !beslagBeeindigd

/-- Hoe een apparaat is beveiligd (art. 558). -/
@[artikel "558"]
inductive Apparaatbeveiliging where
  | vingerafdruk
  | iris
  | gezicht
  | toegangscode
  deriving DecidableEq, Repr

/-- **Art. 558: een verdachte mag met geweld zijn vinger op de telefoon krijgen, maar hoeft zijn code niet te geven.** Alleen biometrie valt onder het
bevel; art. 125k lid 3 verbiedt een bevel tot ontsleuteling aan de verdachte. -/
@[artikel "558"]
def Apparaatbeveiliging.ontgrendelenTegenWil (bevelOfficier : Bool) (b : Apparaatbeveiliging) : Bool := bevelOfficier && b != .toegangscode

theorem art558_code (b : Bool) : Apparaatbeveiliging.toegangscode.ontgrendelenTegenWil b = false := by cases b <;> rfl

/-! ## Opnamen (art. 560–569) -/

/-- Art. 560: een verkort proces-verbaal als de opsporing op beeld of geluid staat. -/
@[artikel "560" 1, artikel "560" 2, artikel "560" 3]
def art560_uitstellen (vastgelegdOpOpname : Bool) : Bool := vastgelegdOpOpname

/-- Wie alsnog een volledig proces-verbaal kan bevelen van wat op de opname staat (art. 561 en 563), ook bij het hof (art. 569 lid 1). -/
@[artikel "561", artikel "563", artikel "569" 1]
inductive BeveltVolledig where
  /-- Vóór de zitting (art. 561). -/ | voorzitter
  /-- Na aanvang (art. 563). -/ | zittingsgerecht
  | verdachte
  deriving DecidableEq, Repr

/-- Art. 561 en 563: de voorzitter kan het voor de aanvang van het onderzoek op de zitting, het gerecht daarna. -/
@[artikel "561", artikel "563", artikel "569" 1]
def BeveltVolledig.bevoegd (zittingBegonnen : Bool) : BeveltVolledig → Bool
  | .voorzitter => !zittingBegonnen
  | .zittingsgerecht => zittingBegonnen
  | .verdachte => false

/-- **Op elk moment kan precies één alsnog een volledig proces-verbaal bevelen**; de verdachte kan er alleen om vragen. -/
theorem art563_altijdEen (z : Bool) : ([BeveltVolledig.voorzitter, .zittingsgerecht, .verdachte].filter (·.bevoegd z)).length = 1 := by
  cases z <;> decide

/-- Art. 565 en 567: een opname is een wettig bewijsmiddel, en telt tegen de verdachte alleen als zij is vertoond (art. 301). -/
@[artikel "565" 1, artikel "565" 2, artikel "567", artikel "569" 1, artikel "569" 2]
def art567_tegenVerdachte (behandeling : Stukbehandeling) : Bool := behandeling.tegenVerdachte

/-! ## Hulpofficier (art. 570) -/

/-- Art. 570: mag de aangewezen hulpofficier deze bevoegdheid van de officier uitoefenen? Sinds 1 juli 2026 alleen die van art. 116 lid 3 en 4, over de teruggave
van beslag. -/
@[artikel "570" 1, artikel "570" 2]
def art570_hulpofficier (artikel : String) (lid : Nat) : Bool := artikel == "116" && (lid == 3 || lid == 4)

/-- **De proef waarin de hulpofficier gegevens kon vorderen is voorbij.** Geen enkele bijzondere bevoegdheid tot opsporing komt hem nog via art. 570 toe; tot
1 juli 2026 waren dat onder meer art. 126nb, 126nd en 126ne. -/
theorem art570_geenBijzondereOpsporing (b : Opsporingsbevoegdheid) (r : Regime) (lid : Nat) :
    (b.artikel r).any (art570_hulpofficier · lid) = false := by
  cases b <;> cases r <;> simp [Opsporingsbevoegdheid.artikel, art570_hulpofficier]

/-! ## Mediation (art. 571–575) -/

/-- Een mediation tussen verdachte en slachtoffer (art. 571–573). -/
@[artikel "571", artikel "572" 1, artikel "572" 2, artikel "572" 3, artikel "573" 1, artikel "573" 2]
structure Mediation where
  positief : Bool
  /-- De rechtbank vindt verdere behandeling niet nodig. -/
  kanEindigen : Bool
  officierWilDoor : Bool := false
  verdachteWilDoor : Bool := false
  deriving DecidableEq, Repr

/-- Art. 572 en 573 lid 1–3 en 5: kan de rechtbank verklaren dat de zaak is geëindigd? Sinds 1 juli 2026 kan zij daar geen voorwaarden of termijn meer aan
verbinden. -/
@[artikel "572" 1, artikel "572" 2, artikel "572" 3, artikel "573" 1, artikel "573" 2, artikel "573" 3, artikel "573" 5]
def Mediation.eindigt (m : Mediation) : Bool := m.positief && m.kanEindigen && !m.officierWilDoor && !m.verdachteWilDoor

/-- **Het slachtoffer kan het einde van de zaak niet tegenhouden, de officier wel**: art. 573 lid 2 noemt alleen officier, verdachte en raadsman. -/
theorem art573_vetoOfficier (m : Mediation) (h : m.officierWilDoor = true) : m.eindigt = false := by simp [Mediation.eindigt, h]

/-- Art. 573 lid 4: kan de verdachte voor hetzelfde feit opnieuw worden vervolgd? Na de verklaring niet, tenzij hij de afspraken voor herstel uit de mediation
niet nakomt. -/
@[artikel "573" 4]
def art573_opnieuw (geeindigdVerklaard afsprakenNagekomen : Bool) : Bool := !geeindigdVerklaard || !afsprakenNagekomen

/-- **Wie zijn afspraken met het slachtoffer nakomt, is van de zaak af**; wie dat niet doet, kan alsnog terechtstaan. Tot wanneer hij de tijd heeft, zegt de wet
niet meer: de termijn van de rechter is vervallen. -/
theorem art573_nakomen : art573_opnieuw true true = false ∧ art573_opnieuw true false = true := by decide

/-- Bij welk gerecht mediation kan: de rechtbank (art. 572) en sinds 1 juli 2026 het gerechtshof (art. 574a). -/
@[artikel "572" 1, artikel "574a"]
def mediationMogelijk : Gerecht → Bool
  | .rechtbank | .gerechtshof => true
  | .hogeRaad => false

/-- **Zonder art. 574a kon het hof geen mediation beproeven**: art. 415 past alleen art. 268–353 en 356–366 op het hof toe. -/
theorem art574a_nodig : mediationMogelijk .gerechtshof = true ∧ ([571, 572, 573, 574].any art415_bereik) = false := by decide

/-- Art. 574 en 575: het vonnis legt uit hoe met de afspraken rekening is gehouden; bij AMvB kan de titel tot bepaalde arrondissementen worden
beperkt. -/
@[artikel "574", artikel "575"]
def art574_verantwoord (afspraken verantwoord : Bool) : Bool := !afspraken || verantwoord

end Wetgeving.WetboekVanStrafvordering
