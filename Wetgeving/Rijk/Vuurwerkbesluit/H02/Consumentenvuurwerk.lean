import Basis.VerkeerdeVerwijzing
import Basis.Verwijzing
import Wetgeving.Rijk.Vuurwerkbesluit.H01.Begrippen

/-!
# Vuurwerkbesluit, hoofdstuk 2: verkoop en voorhanden hebben; en het afsteken (art. 1.2.2 en 3B.1)

Bron: BWBR0013360, toestand 1 augustus 2026. <https://wetten.overheid.nl/BWBR0013360/2026-08-01>
Die toestand bevat het Besluit veilige jaarwisseling (Stb. 2026, 168).

Uitgewerkt: art. 1.1.5, 1.2.4 lid 1 en 2 onder a, 1.2.5 lid 2, 2.3.3 lid 1 en 2, 2.3.4–2.3.7, 3B.1 lid 1 en 3B.4 lid 1.
De ontheffing (art. 2.3.2–2.3.2b) staat in `H02/Ontheffing.lean`, de tekst op de verpakking in `H02/Aanduiding.lean`.

Keuzes:
* Een tijdstip is maand, dag en minuut in lokale kloktijd. "tussen 12.00 en 18.00 uur" is halfopen, zoals in de APV.
* "voor iedere 25 kg vuurwerk" (art. 2.3.6) lezen we als: voor iedere begonnen 25 kg. De toelichting zegt "ten minste een
  vuurwerkbril en een afsteeklont per 25 kilogram"; bij afronden naar beneden kreeg wie 20 kg koopt geen bril.
* De situatie van art. 2.3.6 in art. 3B.1: zie `Lezing3B_1`.
-/

namespace Wetgeving.Vuurwerkbesluit

/-- Een tijdstip in lokale tijd. -/
structure Moment where
  maand : Nat
  dag : Nat
  /-- Minuten sinds middernacht. -/
  minuut : Nat := 12 * 60
  deriving DecidableEq, Repr

/-! ## Verkoop -/

/-- Degene aan wie het vuurwerk ter beschikking wordt gesteld. -/
inductive Ontvanger where
  | gespecialiseerd (p : Art1_1_2a_Persoon)
  /-- Art. 1.1.1 lid 1: houder van een geldige ontheffing van de burgemeester. -/
  | ontheffinghouder
  | particulier
  deriving DecidableEq, Repr

/-- Feiten over het ter beschikking stellen van vuurwerk. -/
structure Verkoop where
  artikel : PyrotechnischArtikel
  moment : Moment
  ontvanger : Ontvanger := .particulier
  /-- Gewicht van het verpakte vuurwerk, in gram (art. 2.3.3 lid 2). -/
  gewichtGram : Nat
  leeftijd : Nat
  bedrijfsmatig : Bool
  /-- Art. 2.3.4 lid 1: in een ruimte voor verkoop aan particulieren (art. 4.1046 Bal). -/
  inVerkoopruimte : Bool
  /-- Art. 2.3.4 lid 2: door of in opdracht van de verkoper bezorgd op het afsteekterrein. -/
  bezorgdOpAfsteekterrein : Bool := false
  /-- Art. 2.3.6: het aantal verstrekte veiligheidsbrillen en aansteeklonten. -/
  brillen : Nat := 0
  lonten : Nat := 0
  instructies : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2.3.3 lid 2: 31 december tussen 12.00 en 18.00 uur. -/
@[artikel "2.3.3" 2]
def art2_3_3_lid2_tijdvak (m : Moment) : Bool :=
  m.maand == 12 && m.dag == 31 && decide (12 * 60 ≤ m.minuut) && decide (m.minuut < 18 * 60)

/-- Art. 2.3.3 lid 2: ten hoogste 200 kg verpakt aangewezen vuurwerk van F2 aan een ontheffinghouder, in het tijdvak. -/
@[artikel "2.3.3" 2]
def art2_3_3_lid2_uitgezonderd (v : Verkoop) : Bool :=
  art2_3_3_lid2_tijdvak v.moment && decide (v.gewichtGram ≤ 200000) && v.artikel.categorie == .f2 &&
    art2_1_1_aangewezen v.artikel && v.ontvanger == .ontheffinghouder

/-- **Art. 2.3.3 lid 1** met art. 2.3.7: consumentenvuurwerk alleen aan personen met gespecialiseerde kennis. -/
@[artikel "2.3.3" 1]
def art2_3_3_verboden (v : Verkoop) : Bool :=
  art1_1_1_consumentenvuurwerk v.artikel && !art1_1_1_fopEnScherts v.artikel &&
    !(v.ontvanger matches .gespecialiseerd _) && !art2_3_3_lid2_uitgezonderd v

/-- Art. 2.3.4: bedrijfsmatig aan een particulier of ontheffinghouder, buiten de verkoopruimte. Dit artikel geldt ook voor
fop- en schertsvuurwerk: art. 2.3.7 noemt het niet. -/
@[artikel "2.3.4"]
def art2_3_4_verboden (v : Verkoop) : Bool :=
  art1_1_1_consumentenvuurwerk v.artikel && !(v.ontvanger matches .gespecialiseerd _) && v.bedrijfsmatig &&
    !v.inVerkoopruimte && !v.bezorgdOpAfsteekterrein

/-- Art. 2.3.5: minimumleeftijd 12 (F1) of 16 jaar (F2). -/
@[artikel "2.3.5"]
def art2_3_5_minimumleeftijd : Categorie → Nat
  | .f1 => 12
  | _ => 16

/-- Art. 2.3.5: "verkopen of anderszins ter beschikking te stellen aan particulieren jonger dan". Cadeau geven telt dus
mee. -/
@[artikel "2.3.5"]
def art2_3_5_verboden (v : Verkoop) : Bool :=
  art1_1_1_consumentenvuurwerk v.artikel && v.ontvanger == .particulier &&
    decide (v.leeftijd < art2_3_5_minimumleeftijd v.artikel.categorie)

/-- Art. 2.3.6: het aantal brillen en lonten, één voor iedere begonnen 25 kg. -/
@[artikel "2.3.6"]
def art2_3_6_aantal (gewichtGram : Nat) : Nat := (gewichtGram + 24999) / 25000

/-- Art. 2.3.6 met art. 2.3.7: aan een ontheffinghouder zonder genoeg brillen en lonten, of zonder instructies. -/
@[artikel "2.3.6"]
def art2_3_6_verboden (v : Verkoop) : Bool :=
  art1_1_1_consumentenvuurwerk v.artikel && !art1_1_1_fopEnScherts v.artikel && v.ontvanger == .ontheffinghouder &&
    !(decide (art2_3_6_aantal v.gewichtGram ≤ v.brillen) && decide (art2_3_6_aantal v.gewichtGram ≤ v.lonten) &&
      v.instructies)

/-- Art. 2.3.3–2.3.6: het ter beschikking stellen is verboden. -/
@[artikel "2.3.3"]
def verkoop_verboden (v : Verkoop) : Bool :=
  art2_3_3_verboden v || art2_3_4_verboden v || art2_3_5_verboden v || art2_3_6_verboden v

/-- Consumentenvuurwerk dat geen fop- en schertsvuurwerk is, mag nooit aan een gewone particulier worden verkocht. -/
theorem verkoop_particulierNooit (v : Verkoop) (hp : v.ontvanger = .particulier)
    (hc : art1_1_1_consumentenvuurwerk v.artikel = true) (hf : art1_1_1_fopEnScherts v.artikel = false) :
    verkoop_verboden v = true := by
  simp [verkoop_verboden, art2_3_3_verboden, art2_3_3_lid2_uitgezonderd, hp, hc, hf]

/-- Voor aangewezen F1 tellen bij verkoop aan een particulier alleen de leeftijd en, voor een winkel, de verkoopruimte (of de
bezorging op een afsteekterrein). De dag en het gewicht maken niet uit. -/
theorem verkoop_f1 (v : Verkoop) (hp : v.ontvanger = .particulier) (hf : v.artikel.categorie = .f1)
    (ha : art2_1_1_aangewezen v.artikel = true) :
    verkoop_verboden v =
      ((v.bedrijfsmatig && !v.inVerkoopruimte && !v.bezorgdOpAfsteekterrein) || decide (v.leeftijd < 12)) := by
  simp [verkoop_verboden, art2_3_3_verboden, art2_3_4_verboden, art2_3_5_verboden, art2_3_6_verboden,
    art2_1_1_aangewezen_consumentenvuurwerk _ ha, (art1_1_1_f1 _ hf).2.1, hp, hf, art2_3_5_minimumleeftijd]

/-- Bij 200 kg horen acht brillen, bij 20 kg één, bij 26 kg twee. -/
theorem art2_3_6_brillen :
    art2_3_6_aantal 200000 = 8 ∧ art2_3_6_aantal 20000 = 1 ∧ art2_3_6_aantal 26000 = 2 := by decide

/-! ## Afsteken -/

/-- Feiten over het tot ontbranding brengen. -/
structure Afsteken where
  artikel : PyrotechnischArtikel
  gebruiker : Gebruiker := {}
  moment : Moment
  uitzondering : Option Art1_1_3_Uitzondering := none
  deriving DecidableEq, Repr

/-- **Interpretatiekeuze.** Art. 3B.1 lid 1 eist een vergunning voor het afsteken "met uitzondering van de situatie, bedoeld
in artikel 2.3.6". Tot 1 augustus 2026 ging art. 2.3.6 over afsteken "anders dan bedrijfsmatig". Nu gaat het over brillen
en lonten bij de verkoop, maar art. 3B.1 is niet aangepast. -/
inductive Lezing3B_1 where
  /-- De uitzondering is gebleven wat zij was: vuurwerk dat anders dan bedrijfsmatig wordt afgestoken. Zo leest ook de
  toelichting het: "Het afsteken van F1-vuurwerk (fop- en schertsvuurwerk) blijft gedurende het hele jaar toegestaan"
  (Stb. 2026, 168, par. 1). Ook vraagt art. 3B.2 lid 2 onder b van de aanvrager bewijs dat hij bedrijfsmatig werkt; een
  particulier kan de vergunning dus niet krijgen. -/
  | strekking
  /-- De verwijzing gaat naar het nieuwe art. 2.3.6. Dat beschrijft geen afsteken, dus niets is uitgezonderd. -/
  | letterlijk
  deriving DecidableEq, Repr

/-- De uitzondering van art. 3B.1 lid 1, per lezing. -/
@[artikel "3B.1" 1]
def art3B_1_lid1_uitgezonderd (l : Lezing3B_1) (f : Afsteken) : Bool :=
  match l with
  | .strekking => !f.gebruiker.bedrijfsmatig && art1_1_1_vuurwerk f.artikel
  | .letterlijk => false

/-- Art. 3B.1 lid 1 is van toepassing: vuurwerk of een theaterartikel, buiten de uitzondering en buiten een
onderzoeksinstelling (art. 1.1.5). Voor theaterartikelen (T1, T2) geldt het vergunningvereiste ook buiten beroep of
bedrijf. -/
@[artikel "3B.1" 1, artikel "1.1.5"]
def art3B_1_lid1_vanToepassing (f : Afsteken) (l : Lezing3B_1 := .strekking) : Bool :=
  art1_1_3_vanToepassing f.artikel f.uitzondering && !art3B_1_lid1_uitgezonderd l f &&
    !f.gebruiker.onderzoeksinstelling

/-- **Art. 3B.1 lid 1**: verboden zonder toepassingsvergunning. -/
@[artikel "3B.1" 1]
def art3B_1_lid1_verboden (f : Afsteken) (l : Lezing3B_1 := .strekking) : Bool :=
  art3B_1_lid1_vanToepassing f l && !f.gebruiker.toepassingsvergunning

/-- **Bevinding.** Letterlijk gelezen mag een burger niets meer afsteken, ook geen sterretje van F1: overal is een vergunning
voor nodig. Naar de strekking geldt de vergunningplicht niet voor vuurwerk dat een burger afsteekt. -/
@[verkeerdeVerwijzing in "3B.1" lid 1, staat "2.3.6", bedoeld onbekend]
theorem art3B_1_burger (a : PyrotechnischArtikel) (m : Moment) (h : art1_1_1_vuurwerk a = true) :
    art3B_1_lid1_verboden { artikel := a, moment := m } .letterlijk = true ∧
    art3B_1_lid1_verboden { artikel := a, moment := m } .strekking = false := by
  simp [art3B_1_lid1_verboden, art3B_1_lid1_vanToepassing, art3B_1_lid1_uitgezonderd, art1_1_3_vanToepassing, h]

/-- Art. 3B.1 lid 3 onder a met art. 3B.4 lid 1: een vergunninghouder heeft toestemming van
gedeputeerde staten nodig, tenzij het om ten hoogste 200 kg consumentenvuurwerk of 20 kg
theaterartikelen gaat; dan volstaat een melding. -/
@[artikel "3B.4" 1]
def art3B_4_lid1_meldingVolstaat (a : PyrotechnischArtikel) (gewichtKg : Nat) : Bool :=
  (art1A_1_3_lid3_b_theatergebruik a.categorie && decide (gewichtKg ≤ 20)) ||
    (art1_1_1_consumentenvuurwerk a && decide (gewichtKg ≤ 200))

/-- Voor vuurwerk van F3 en F4 volstaat een melding nooit, hoe weinig het ook is. -/
theorem art3B_4_professioneel (a : PyrotechnischArtikel) (kg : Nat) (h : a.categorie = .f3 ∨ a.categorie = .f4) :
    art3B_4_lid1_meldingVolstaat a kg = false := by
  rcases h with h | h <;>
    simp [art3B_4_lid1_meldingVolstaat, art1A_1_3_lid3_b_theatergebruik, art1_1_1_consumentenvuurwerk, h]

/-- **Koppelpunt voor APV 4:6 lid 3.** Het Vuurwerkbesluit voorziet in de situatie: het besluit regelt dit afsteken met het
verbod op professioneel vuurwerk (art. 1.2.2 lid 3), de vergunningplicht (art. 3B.1) of de voorschriften bij een
ontheffing (art. 2.3.2a). Het verbod op ander vuurwerk van F2 staat in de Wet milieubeheer en niet in dit besluit. -/
def afsteken_voorziet (f : Afsteken) : Bool :=
  art1_1_3_vanToepassing f.artikel f.uitzondering &&
    (art1_2_2_lid3_verboden f.artikel f.gebruiker || art3B_1_lid1_vanToepassing f ||
      (f.gebruiker.ontheffing && f.artikel.categorie == .f2 && art2_1_1_aangewezen f.artikel))

/-! ## Voorhanden hebben en vervoeren -/

/-- Art. 1.2.4 lid 2 onder a: van 31 december 12.00 uur tot 1 januari 18.00 uur. -/
@[artikel "1.2.4" 2]
def art1_2_4_lid2_a_tijdvak (m : Moment) : Bool :=
  (m.maand == 12 && m.dag == 31 && decide (12 * 60 ≤ m.minuut)) ||
    (m.maand == 1 && m.dag == 1 && decide (m.minuut < 18 * 60))

/-- **Art. 1.2.4 lid 1 en lid 2 onder a**, met art. 2.3.7: consumentenvuurwerk voorhanden hebben. Alleen een ontheffinghouder
mag het, in het tijdvak, ten hoogste 200 kg verpakt, op een plaats die niet voor het publiek toegankelijk is. (De onderdelen
b–d en lid 4 betreffen professioneel gebruik, opslag en vervoer.) -/
@[artikel "1.2.4"]
def art1_2_4_consumentVerboden (a : PyrotechnischArtikel) (m : Moment) (gewichtGram : Nat)
    (publiekToegankelijk ontheffing : Bool) : Bool :=
  art1_1_1_consumentenvuurwerk a && !art1_1_1_fopEnScherts a &&
    !(ontheffing && art1_2_4_lid2_a_tijdvak m && a.categorie == .f2 && decide (gewichtGram ≤ 200000) &&
      !publiekToegankelijk)

/-- Wat een ontheffinghouder volgens art. 2.3.3 mag kopen, mag hij op dat moment ook hebben, buiten het publiek om. -/
theorem art2_3_3_art1_2_4 (v : Verkoop) (h : art2_3_3_lid2_uitgezonderd v = true) :
    art1_2_4_consumentVerboden v.artikel v.moment v.gewichtGram false true = false := by
  simp only [art2_3_3_lid2_uitgezonderd, art2_3_3_lid2_tijdvak, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hm, hu⟩, _⟩, hg⟩, hf⟩, _⟩, _⟩ := h
  simp [art1_2_4_consumentVerboden, art1_2_4_lid2_a_tijdvak, hm.1, hm.2, hu, hg, hf]

/-- Art. 1.2.5 lid 2: voor wie de lading blijkens een vrachtbrief of cognossement is bestemd. -/
@[artikel "1.2.5" 2]
inductive Art1_2_5_Bestemming where
  /-- a: mag het vuurwerk opslaan volgens het Besluit activiteiten leefomgeving. -/
  | opslag
  /-- b: houder van een toepassingsvergunning. -/
  | vergunninghouder
  /-- c: buiten Nederland, met gemelde gegevens. -/
  | uitvoer
  /-- d: ontheffinghouder. -/
  | ontheffinghouder
  deriving DecidableEq, Repr

/-- Art. 1.2.5 lid 2 met art. 2.3.7: vuurwerk of theaterartikelen vervoeren is verboden zonder een vrachtbrief of cognossement
voor een van de genoemde bestemmingen. Fop- en schertsvuurwerk is uitgezonderd. De vrijstelling van 25 kg voor eigen
gebruik is vervallen. -/
@[artikel "1.2.5" 2, artikel "2.3.7"]
def art1_2_5_lid2_verboden (a : PyrotechnischArtikel) (aangetoond : Option Art1_2_5_Bestemming) : Bool :=
  (art1_1_1_consumentenvuurwerk a || art1_1_1_professioneelVuurwerk a ||
    art1A_1_3_lid3_b_theatergebruik a.categorie) && !art1_1_1_fopEnScherts a && aangetoond.isNone

/-! ## Eigenschappen -/

/-- Wat het besluit verbiedt af te steken, regelt het ook, als het op het vuurwerk van toepassing is. -/
theorem afsteken_verboden_voorziet (f : Afsteken) (hv : art1_1_3_vanToepassing f.artikel f.uitzondering = true)
    (h : (art1_2_2_lid3_verboden f.artikel f.gebruiker || art3B_1_lid1_verboden f) = true) :
    afsteken_voorziet f = true := by
  simp only [art3B_1_lid1_verboden, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · simp [afsteken_voorziet, hv, h]
  · simp [afsteken_voorziet, hv, h.1]

/-- F1 door een particulier: het besluit regelt het afsteken niet, dus de APV (4:6) vult aan. -/
theorem f1_nietVoorzien (f : Afsteken) (h : f.artikel.categorie = .f1) (hb : f.gebruiker.bedrijfsmatig = false) :
    afsteken_voorziet f = false := by
  have ⟨h1, _, h3⟩ := art1_1_1_f1 f.artikel h
  simp [afsteken_voorziet, art3B_1_lid1_vanToepassing, art3B_1_lid1_uitgezonderd, art1_2_2_lid3_verboden,
    art1A_1_3_lid3_b_theatergebruik, h, h1, h3, hb]

/-- Niet ingedeeld (illegaal) vuurwerk en een theaterartikel, door een particulier: het besluit voorziet in beide gevallen en
verbiedt het afsteken. -/
example :
    let illegaal : Afsteken :=
      { artikel := { categorie := .nietIngedeeld, alsVuurwerkGebruikt := true }, moment := ⟨12, 1, 1200⟩ }
    let theater : Afsteken := { artikel := { categorie := .t2 }, moment := ⟨12, 1, 1200⟩ }
    (afsteken_voorziet illegaal && art1_2_2_lid3_verboden illegaal.artikel illegaal.gebruiker &&
      afsteken_voorziet theater && art3B_1_lid1_verboden theater) = true := by decide

/-- Op 31 december om 11.59 uur mag de winkel nog niet leveren, om 12.00 uur wel en om 18.00 uur niet meer. -/
theorem art2_3_3_lid2_grenzen :
    art2_3_3_lid2_tijdvak ⟨12, 31, 719⟩ = false ∧ art2_3_3_lid2_tijdvak ⟨12, 31, 720⟩ = true ∧
      art2_3_3_lid2_tijdvak ⟨12, 31, 1080⟩ = false ∧ art2_3_3_lid2_tijdvak ⟨12, 30, 720⟩ = false := by decide

end Wetgeving.Vuurwerkbesluit
