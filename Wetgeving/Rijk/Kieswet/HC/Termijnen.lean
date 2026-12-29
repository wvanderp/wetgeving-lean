import Wetgeving.Rijk.Kieswet.HC.Zittingsduur

/-!
# Kieswet: de kalender rond een verkiezing

Bron: BWBR0004627, toestand 1 oktober 2026 (zie `HA/Begrippen.lean`).

De wet rekent bijna elke termijn vanaf de kandidaatstelling of de stemming. Een `Termijn` legt die afstand
vast; `Termijn.dag` rekent haar uit en past art. Z 12 toe: valt de dag op een zaterdag, zondag of
algemeen erkende feestdag, dan geldt de eerstvolgende dag die dat niet is, ook bij terugrekenen (lid 2).

Het derde veld is het uur, in minuten na middernacht, als de wet er een noemt.
-/

namespace Wetgeving.Kieswet

/-- De twee dagen waaraan de termijnen vastzitten. -/
structure Verkiezingsdagen where
  kandidaatstelling : Dag
  stemming : Dag
  deriving DecidableEq, Repr

/-- Een termijn, gerekend vanaf een van de twee dagen. -/
inductive Termijn where
  | voorKandidaatstelling (dagen : Nat)
  | naKandidaatstelling (dagen : Nat)
  | voorStemming (dagen : Nat)
  | naStemming (dagen : Nat)
  deriving DecidableEq, Repr

/-- De dag van de termijn, na toepassing van art. Z 12. -/
@[artikel "Z 12"]
def Termijn.dag (v : Verkiezingsdagen) : Termijn → Dag
  | .voorKandidaatstelling n => art_Z12_verschuif (v.kandidaatstelling - n)
  | .naKandidaatstelling n => art_Z12_verschuif (v.kandidaatstelling + n)
  | .voorStemming n => art_Z12_verschuif (v.stemming - n)
  | .naStemming n => art_Z12_verschuif (v.stemming + n)

/-- Is iets op dag `d` op tijd, als `t` de uiterste dag is? -/
def Termijn.opTijd (t : Termijn) (v : Verkiezingsdagen) (d : Dag) : Bool := decide (d ≤ t.dag v)

/-- Een tijdstip van de dag in minuten na middernacht. -/
def uur (u : Nat) (minuten : Nat := 0) : Nat := 60 * u + minuten

/-! ## Vóór de kandidaatstelling -/

/-- Art. G 1–G 3 lid 1 en G 1a lid 1: later ontvangen of aangevulde registratieverzoeken tellen pas voor de
volgende verkiezing. Voor de Eerste Kamer ligt de grens op de negenentwintigste dag (art. Q 6 lid 2). -/
@[artikel "G 1" 1, artikel "G 1a" 1, artikel "G 2" 1, artikel "G 2a" 1, artikel "G 3" 1, artikel "Q 6" 2]
def art_G1_registratieverzoek (orgaan : Vertegenwoordiging) : Termijn :=
  .voorKandidaatstelling (if orgaan == .eersteKamer then 29 else 42)

/-- Art. G 1 lid 8, G 2 lid 8 en Ya 15 lid 3: de mededeling van de geregistreerde aanduidingen. -/
@[artikel "G 1" 8, artikel "G 2" 8, artikel "Ya 15" 3]
def art_G1_lid8_mededeling : Termijn := .voorKandidaatstelling 40

/-- Art. H 1 lid 2: waar en wanneer de lijsten kunnen worden ingeleverd. -/
@[artikel "H 1" 2]
def art_H1_lid2_mededeling : Termijn := .voorKandidaatstelling (weken 3)

/-- Art. H 4 lid 3: de eerste dag waarop een kiezer een ondersteuningsverklaring kan tekenen. -/
@[artikel "H 4" 3]
def art_H4_lid3_vanaf (v : Verkiezingsdagen) : Dag := v.kandidaatstelling - 14

/-- Art. H 4 lid 3: veertien dagen vooraf, of op de dag van de kandidaatstelling. -/
@[artikel "H 4" 3]
def art_H4_lid3_tijdig (v : Verkiezingsdagen) (ondertekend : Dag) : Bool :=
  decide (art_H4_lid3_vanaf v ≤ ondertekend) && decide (ondertekend ≤ v.kandidaatstelling)

/-- Art. H 1 lid 1 en R 1 lid 1: inleveren op de dag van de kandidaatstelling, van negen tot zeventien uur. -/
@[artikel "H 1" 1, artikel "R 1" 1, artikel "Ya 4"]
def art_H1_lid1_opTijd (v : Verkiezingsdagen) (dag : Dag) (minuut : Nat) : Bool :=
  dag == v.kandidaatstelling && decide (uur 9 ≤ minuut) && decide (minuut < uur 17)

/-- Art. Y 32 lid 3: het verzoek van een burger van een andere lidstaat om hier voor het Europees Parlement te
stemmen, uiterlijk op de dag van de kandidaatstelling. -/
@[artikel "Y 32" 3]
def art_Y32_lid3_verzoek : Termijn := .naKandidaatstelling 0

/-! ## Het onderzoek van de lijsten -/

/-- Art. I 1 lid 1: de zitting op de dag na de kandidaatstelling, om zestien uur. -/
@[artikel "I 1" 1]
def art_I1_zitting (v : Verkiezingsdagen) : Dag := (Termijn.naKandidaatstelling 1).dag v

/-- Art. I 2 lid 2 (twee dagen) en S 1 lid 4 (derde dag): de laatste dag voor herstel van verzuimen, tot
zeventien uur. `zitting` is de dag van het onderzoek. -/
@[artikel "I 2" 2, artikel "S 1" 4]
def art_I2_lid2_herstelTot (orgaan : Vertegenwoordiging) (zitting : Dag) : Dag :=
  art_Z12_verschuif (zitting + if orgaan == .eersteKamer then 3 else 2)

/-- Art. I 4: de beslissing over de lijsten, op de dag na de hersteltermijn, om zeventien uur. -/
@[artikel "I 4"]
def art_I4_beslissing (orgaan : Vertegenwoordiging) (v : Verkiezingsdagen) : Dag :=
  art_Z12_verschuif (art_I2_lid2_herstelTot orgaan (art_I1_zitting v) + 1)

/-- Art. S 2 lid 1: voor de Eerste Kamer uiterlijk op de tiende dag na de kandidaatstelling. -/
@[artikel "S 2" 1]
def art_S2_beslissing : Termijn := .naKandidaatstelling 10

/-- Art. I 7 lid 1 en S 5: beroep binnen vier dagen, in plaats van zes weken (art. 6:7 Awb). -/
@[artikel "I 7" 1, artikel "S 5"]
def art_I7_lid1_beroepTot (beslissing : Dag) : Dag := art_Z12_verschuif (beslissing + 4)

/-- Art. I 7 lid 3: uitspraak uiterlijk op de zesde dag na ontvangst van het beroepschrift. -/
@[artikel "I 7" 3]
def art_I7_lid3_uitspraakTot (ontvangen : Dag) : Dag := art_Z12_verschuif (ontvangen + 6)

/-- Art. G 5 lid 1 en Q 6 lid 5: beroep over een aanduiding, uiterlijk op de zesde dag na de dagtekening. -/
@[artikel "G 5" 1, artikel "Q 6" 5]
def art_G5_beroepTot (dagtekening : Dag) : Dag := art_Z12_verschuif (dagtekening + 6)

/-- Art. S 13: de lijsten voor de Eerste Kamer staan uiterlijk zeven dagen voor de stemming in de
Staatscourant. -/
@[artikel "S 13"]
def art_S13_openbaar : Termijn := .voorStemming 7

/-- Art. H 10a lid 4 en R 9a lid 4: de volgorde die een groepering voor benoemingen vaststelt. -/
@[artikel "H 10a" 4, artikel "R 9a" 4]
def art_H10a_lid4_volgorde : Termijn := .naKandidaatstelling (weken 2)

/-! ## Vóór de stemming -/

/-- Art. M 6 lid 3: de briefstembewijzen voor kiezers buiten Nederland. -/
@[artikel "M 6" 3]
def art_M6_lid3_verzending : Termijn := .voorStemming (weken 12)

/-- Art. D 3 lid 2: een aanvraag om registratie als kiezer buiten Nederland, uiterlijk op de tweeënveertigste dag voor de stemming. -/
@[artikel "D 3" 2]
def art_D3_lid2_aanvraag : Termijn := .voorStemming 42

/-- Art. D 3 lid 3: een aanvraag om zo'n registratie te wijzigen, uiterlijk op de drieënzestigste dag. -/
@[artikel "D 3" 3]
def art_D3_lid3_wijziging : Termijn := .voorStemming 63

/-- Art. D 3 lid 2, tweede zin: wie te laat is, wordt niet afgewezen; zijn aanvraag telt voor de volgende verkiezing. `none` in de lijst
verkiezingen: er is er geen meer bekend. -/
@[artikel "D 3" 2]
def art_D3_lid2_teltVoor (ontvangen : Dag) (verkiezingen : List Verkiezingsdagen) : Option Verkiezingsdagen :=
  verkiezingen.find? fun v => art_D3_lid2_aanvraag.opTijd v ontvangen

/-- Een aanvraag telt nooit voor een verkiezing waarvoor zij te laat was. -/
theorem art_D3_lid2_nooitTeLaat (d : Dag) (l : List Verkiezingsdagen) (v : Verkiezingsdagen) (h : art_D3_lid2_teltVoor d l = some v) :
    d ≤ art_D3_lid2_aanvraag.dag v := by
  simpa [Termijn.opTijd] using List.find?_some h

/-- Art. Ua 4 lid 2: op deze dag wordt geteld hoeveel kiezers voor het kiescollege van niet-ingezetenen zijn geregistreerd, 34 dagen voor de
stemming. Interpretatiekeuze: bedoeld is de stemming voor het kiescollege; tot 12 februari 2025 stond dat er ("vijf weken voor de dag van
de stemming voor de verkiezing van de leden van het kiescollege"). -/
@[artikel "Ua 4" 2]
def art_Ua4_lid2_peildag (stemming : Dag) : Dag := stemming - 34

/-- **Wie zich op tijd aanmeldt, kan op de teldag geregistreerd zijn**: er zitten acht dagen tussen. De andere lezing, de stemming voor de
Eerste Kamer, brengt de teldag precies op de dag van de kandidaatstelling voor de Eerste Kamer (art. T 1). -/
theorem art_Ua4_lid2_naAanvraag (stemming kandidaatstellingEK : Nat) (h : 42 ≤ stemming) :
    stemming - 42 + 8 = art_Ua4_lid2_peildag stemming ∧ art_Ua4_lid2_peildag (kandidaatstellingEK + 34) = kandidaatstellingEK := by
  unfold art_Ua4_lid2_peildag
  show @Eq Nat _ _ ∧ @Eq Nat (kandidaatstellingEK + 34 - 34) _
  omega

/-- Art. K 3 lid 3, J 8 lid 3 en L 7 lid 1: een schriftelijk verzoek om een kiezerspas, een nieuwe stempas of een
volmacht. Wie buiten Nederland is geregistreerd, heeft voor de kiezerspas en de volmacht zes weken (art.
K 7 lid 2 en L 9 lid 2).

Sinds 12 februari 2025 staat er "dient op de vijfde dag voor de dag van de stemming te zijn ontvangen", zonder "uiterlijk". Wij lezen dat
als een uiterste dag: wat eerder binnenkwam, is op die dag ook ontvangen. -/
@[artikel "J 8" 3, artikel "K 3" 3, artikel "K 7" 2, artikel "L 7" 1, artikel "L 9" 2]
def art_K3_schriftelijk (geregistreerdBuitenNederland : Bool) : Termijn :=
  .voorStemming (if geregistreerdBuitenNederland then weken 6 else 5)

/-- Art. J 8 lid 3 en K 3 lid 3: een mondeling verzoek kan tot de dag voor de stemming, twaalf uur. -/
@[artikel "J 8" 3, artikel "K 3" 3]
def art_K3_mondeling : Termijn × Nat := (.voorStemming 1, uur 12)

/-- Art. M 3 lid 3: een verzoek om per brief te stemmen. -/
@[artikel "M 3" 3]
def art_M3_lid3_verzoek : Termijn := .voorStemming 28

/-- Art. M 6b lid 3 en 4: een vervangend briefstembewijs: schriftelijk uiterlijk op de twaalfde dag, mondeling op de negende dag tot twaalf uur. -/
@[artikel "M 6b" 3, artikel "M 6b" 4]
def art_M6b_verzoek (mondeling : Bool) : Termijn × Nat := if mondeling then (.voorStemming 9, uur 12) else (.voorStemming 12, uur 24)

/-- Art. M 5 lid 3: het uittreksel van ongeldige briefstembewijzen. -/
@[artikel "M 5" 3]
def art_M5_lid3_uittreksel : Termijn := .voorStemming 8

/-- Art. J 1a lid 1, J 4a lid 1, J 7 lid 2 en Na 2 lid 2: de mededeling van afwijkende stemtijden en mobiele
stembureaus, de ontvangst van de stempas en de bekendmaking van de zitting van het gemeentelijk stembureau. -/
@[artikel "J 1a" 1, artikel "J 4a" 1, artikel "J 7" 2, artikel "Na 2" 2]
def art_J7_lid2_stempas : Termijn := .voorStemming 14

/-- Art. J 7a lid 1: het uittreksel van ongeldige stempassen. -/
@[artikel "J 7a" 1]
def art_J7a_lid1_uittreksel : Termijn := .voorStemming 1

/-- Art. N 16 lid 1: het briefstembureau begint niet eerder. -/
@[artikel "N 16" 1]
def art_N16_lid1_vanaf : Termijn := .voorStemming 7

/-! ## Na de stemming -/

/-- Art. M 8 lid 1 en M 9 lid 1: tot wanneer een retourenveloppe op tijd is: rechtstreeks gezonden op de dag van de
stemming om vijftien uur, via een ambassade of consulaat op de vijfde dag erna om zeventien uur. -/
@[artikel "M 8" 1, artikel "M 9" 1]
def art_M8_M9_retourTot (viaVertegenwoordiging : Bool) : Termijn × Nat :=
  if viaVertegenwoordiging then (.naStemming 5, uur 17) else (.naStemming 0, uur 15)

/-- Art. Na 1: de zitting van het gemeentelijk stembureau; bij het waterschap mag zij een dag later. -/
@[artikel "Na 1"]
def art_Na1_zitting (orgaan : Vertegenwoordiging) : List Termijn :=
  if orgaan == .algemeenBestuur then [.naStemming 1, .naStemming 2] else [.naStemming 1]

/-- Art. O 4: de zitting van het hoofdstembureau, om tien uur. -/
@[artikel "O 4"]
def art_O4_zitting : Termijn := .naStemming 5

/-- Art. P 20 lid 1: de uitslag wordt niet eerder dan de achtste dag na de stemming vastgesteld. Voor de Eerste
Kamer geldt die wachttijd niet (art. U 16 lid 1). -/
@[artikel "P 20" 1, artikel "U 16" 1]
def art_P20_lid1_vanaf (orgaan : Vertegenwoordiging) : Termijn :=
  .naStemming (if orgaan == .eersteKamer then 0 else 8)

/-- Art. P 1b lid 3: een melding van een vermeende fout komt uiterlijk 48 uur voor de zitting binnen. Beide
tijdstippen zijn in minuten. -/
@[artikel "P 1b" 3]
def art_P1b_lid3_opTijd (ontvangen zitting : Nat) : Bool := decide (ontvangen + 48 * 60 ≤ zitting)

/-- Art. V 9 lid 1: na een hertelling door het orgaan staat de uitslag uiterlijk op de veertiende dag na de
stemming opnieuw vast. -/
@[artikel "V 9" 1]
def art_V9_lid1_uitslag : Termijn := .naStemming 14

/-- Wie op de dag van de stemming achttien wordt, kan op de dag van de kandidaatstelling al worden geregistreerd:
de vierenveertig dagen van art. D 3 lid 1 zijn die van art. J 1 lid 1. -/
@[artikel "D 3" 1]
def art_D3_lid1_registratieVanaf (achttiendeVerjaardag : Dag) : Dag := achttiendeVerjaardag - 44

theorem art_D3_lid1_sluitAan (kandidaatstelling : Dag) :
    art_D3_lid1_registratieVanaf (kandidaatstelling + 44) = kandidaatstelling := by
  show @Eq Nat _ _
  exact Nat.add_sub_cancel ..

/-! ## Voorbeeld: de gemeenteraadsverkiezing van 18 maart 2026 -/

def raad2026 : Verkiezingsdagen :=
  { kandidaatstelling := art_F1_lid1_kandidaatstelling 2026
    stemming := art_J1_lid1_stemming (art_F1_lid1_kandidaatstelling 2026) }

example : raad2026 = ⟨Datum.nr ⟨2026, 2, 2⟩, Datum.nr ⟨2026, 3, 18⟩⟩ := by decide

/-- **De aanvraag kan nog twee dagen na de kandidaatstelling binnenkomen**, want tussen kandidaatstelling en stemming liggen 44 dagen; een
wijziging moet er negentien dagen vóór de kandidaatstelling zijn. Nagerekend op de dagen van maart 2026. -/
theorem art_D3_rondKandidaatstelling :
    art_D3_lid2_aanvraag.dag raad2026 = raad2026.kandidaatstelling + 2 ∧
      art_D3_lid3_wijziging.dag raad2026 + 19 = raad2026.kandidaatstelling ∧
      art_D3_lid2_teltVoor (raad2026.kandidaatstelling + 3) [raad2026] = none := by decide

/-- De hele reeks ligt in de goede volgorde: registratieverzoek, mededeling, kandidaatstelling, beslissing, laatste
uitspraak in beroep, stempas, schriftelijk en mondeling verzoek, stemming, uitslag. -/
theorem raad2026_volgorde :
    [(art_G1_registratieverzoek .gemeenteraad).dag raad2026, art_G1_lid8_mededeling.dag raad2026,
      raad2026.kandidaatstelling, art_I4_beslissing .gemeenteraad raad2026,
      art_I7_lid3_uitspraakTot (art_I7_lid1_beroepTot (art_I4_beslissing .gemeenteraad raad2026)),
      art_J7_lid2_stempas.dag raad2026, (art_K3_schriftelijk false).dag raad2026,
      art_K3_mondeling.1.dag raad2026, raad2026.stemming, (art_P20_lid1_vanaf .gemeenteraad).dag raad2026] =
    [Datum.nr ⟨2025, 12, 22⟩, Datum.nr ⟨2025, 12, 24⟩, Datum.nr ⟨2026, 2, 2⟩, Datum.nr ⟨2026, 2, 6⟩,
      Datum.nr ⟨2026, 2, 16⟩, Datum.nr ⟨2026, 3, 4⟩, Datum.nr ⟨2026, 3, 13⟩, Datum.nr ⟨2026, 3, 17⟩,
      Datum.nr ⟨2026, 3, 18⟩, Datum.nr ⟨2026, 3, 26⟩] := by decide

/-! ## Elke eis telt

Verander één getal of voorwaarde, en een stelling hieronder klopt niet meer. -/

/-- De verkiezing van het Europees Parlement van 6 juni 2024. Zij viel op een donderdag. Een termijn die bij de ene verkiezing door een weekend opschuift, doet dat bij de
andere niet, zodat de twee kalenders samen ook een verschil van één dag laten zien. -/
def europa2024 : Verkiezingsdagen := ⟨Datum.nr ⟨2024, 4, 23⟩, Datum.nr ⟨2024, 6, 6⟩⟩

/-- **De kalender voor de lijsten**: bekendmaking van de inlevering, beslissing over de lijsten en de volgorde voor benoemingen. -/
theorem kalender_lijsten : [art_H1_lid2_mededeling, art_S2_beslissing, art_H10a_lid4_volgorde].map (fun t => (t.dag raad2026, t.dag europa2024)) =
    [(Datum.nr ⟨2026, 1, 12⟩, Datum.nr ⟨2024, 4, 2⟩), (Datum.nr ⟨2026, 2, 12⟩, Datum.nr ⟨2024, 5, 3⟩), (Datum.nr ⟨2026, 2, 16⟩, Datum.nr ⟨2024, 5, 7⟩)] := by decide

set_option maxRecDepth 8000 in
/-- **De kalender voor wie per brief stemt**: verzending, verzoek, vervangend bewijs op papier en mondeling, uittreksel, begin van de telling en de laatste dag voor een
enveloppe via een ambassade. Wie te laat is voor een brief, kan nog drie dagen langer langskomen. In 2024 viel de laatste dag voor een
verzoek op Hemelvaartsdag; de vrijdag daarna was gelijkgesteld (art. Z 12 lid 4), dus werd het maandag 13 mei. -/
theorem kalender_briefstemmen : [art_M6_lid3_verzending, art_M3_lid3_verzoek, (art_M6b_verzoek false).1, (art_M6b_verzoek true).1, art_M5_lid3_uittreksel, art_N16_lid1_vanaf,
      (art_M8_M9_retourTot true).1].map (fun t => (t.dag raad2026, t.dag europa2024)) =
    [(Datum.nr ⟨2025, 12, 24⟩, Datum.nr ⟨2024, 3, 14⟩), (Datum.nr ⟨2026, 2, 18⟩, Datum.nr ⟨2024, 5, 13⟩), (Datum.nr ⟨2026, 3, 6⟩, Datum.nr ⟨2024, 5, 27⟩),
      (Datum.nr ⟨2026, 3, 9⟩, Datum.nr ⟨2024, 5, 28⟩), (Datum.nr ⟨2026, 3, 10⟩, Datum.nr ⟨2024, 5, 29⟩), (Datum.nr ⟨2026, 3, 11⟩, Datum.nr ⟨2024, 5, 30⟩),
      (Datum.nr ⟨2026, 3, 23⟩, Datum.nr ⟨2024, 6, 11⟩)] := by decide

set_option maxRecDepth 8000 in
/-- **De kalender rond de stemdag**: verzoeken van kiezers in het buitenland, de lijsten voor de Eerste Kamer, het uittreksel van ongeldige passen, het hoofdstembureau en
de nieuwe uitslag na een hertelling door het orgaan. -/
theorem kalender_stemdag : [art_K3_schriftelijk true, art_S13_openbaar, art_J7a_lid1_uittreksel, art_O4_zitting, art_V9_lid1_uitslag].map (fun t => (t.dag raad2026, t.dag europa2024)) =
    [(Datum.nr ⟨2026, 2, 4⟩, Datum.nr ⟨2024, 4, 25⟩), (Datum.nr ⟨2026, 3, 11⟩, Datum.nr ⟨2024, 5, 30⟩), (Datum.nr ⟨2026, 3, 17⟩, Datum.nr ⟨2024, 6, 5⟩),
      (Datum.nr ⟨2026, 3, 23⟩, Datum.nr ⟨2024, 6, 11⟩), (Datum.nr ⟨2026, 4, 1⟩, Datum.nr ⟨2024, 6, 20⟩)] := by decide

/-- **Wie langskomt, heeft tot het middaguur**, zowel voor een kiezerspas of stempas als voor een vervangend briefstembewijs. Een brief mag de hele dag nog binnenkomen. -/
theorem mondeling_totMiddag : art_K3_mondeling.2 = 720 ∧ (art_M6b_verzoek true).2 = 720 ∧ (art_M6b_verzoek false).2 = 24 * 60 := by decide

/-- Een ondersteuningsverklaring tekenen kan van veertien dagen vóór de kandidaatstelling tot en met die dag zelf, dus op vijftien dagen. -/
theorem art_H4_lid3_venster (k s d : Nat) (h : 14 ≤ k) : art_H4_lid3_tijdig ⟨k, s⟩ d = true ↔ k ≤ d + 14 ∧ d ≤ k := by
  have h1 : art_H4_lid3_tijdig ⟨k, s⟩ d = (decide (k - 14 ≤ d) && decide (d ≤ k)) := rfl
  rw [h1, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
  omega

/-- Het beroep over een aanduiding eindigt een week na een blad van maandag, want de zesde dag is een zondag; na een blad van dinsdag ook op maandag, de zesde dag zelf. -/
theorem art_G5_zesdeDag : [2, 3, 4].map (fun d => art_G5_beroepTot (Datum.nr ⟨2026, 11, d⟩)) = [Datum.nr ⟨2026, 11, 9⟩, Datum.nr ⟨2026, 11, 9⟩, Datum.nr ⟨2026, 11, 10⟩] := by decide

/-- **De Eerste Kamer heeft een eigen klok**: registreren kan tot de negenentwintigste dag voor de kandidaatstelling in plaats van de tweeënveertigste, en een verzuim herstellen
kan een dag langer. -/
theorem eersteKamer_eigenKlok : let v : Verkiezingsdagen := ⟨Datum.nr ⟨2026, 9, 9⟩, Datum.nr ⟨2026, 10, 13⟩⟩
    (art_G1_registratieverzoek .eersteKamer).dag v = Datum.nr ⟨2026, 8, 11⟩ ∧ (art_G1_registratieverzoek .tweedeKamer).dag v = Datum.nr ⟨2026, 7, 29⟩ ∧
      art_I2_lid2_herstelTot .eersteKamer (Datum.nr ⟨2026, 9, 8⟩) = Datum.nr ⟨2026, 9, 11⟩ ∧ art_I2_lid2_herstelTot .tweedeKamer (Datum.nr ⟨2026, 9, 8⟩) = Datum.nr ⟨2026, 9, 10⟩ := by decide

/-- Een lijst inleveren kan vanaf negen uur en niet meer om zeventien uur, en alleen op de dag zelf. -/
theorem art_H1_lid1_venster : [uur 8 59, uur 9, uur 16 59, uur 17].map (art_H1_lid1_opTijd raad2026 raad2026.kandidaatstelling) = [false, true, true, false] ∧
    art_H1_lid1_opTijd raad2026 (raad2026.kandidaatstelling + 1) (uur 10) = false := by decide

/-- **Alleen het waterschap mag een dag later tellen**, en een burger van een andere lidstaat kan zich tot en met de dag van de kandidaatstelling melden. -/
theorem telling_enAanmelding (o : Vertegenwoordiging) : (art_Na1_zitting o = [.naStemming 1, .naStemming 2] ↔ o = .algemeenBestuur) ∧
    art_Y32_lid3_verzoek.dag raad2026 = raad2026.kandidaatstelling ∧ (art_M8_M9_retourTot false).1.dag raad2026 = raad2026.stemming := by
  refine ⟨by cases o <;> decide, by decide, by decide⟩

/-- Een melding van een fout moet twee volle etmalen voor de zitting binnen zijn: op de minuut af is op tijd, een minuut later niet. -/
theorem art_P1b_tweeEtmalen (z : Nat) (h : 2880 ≤ z) : art_P1b_lid3_opTijd (z - 2880) z = true ∧ art_P1b_lid3_opTijd (z - 2879) z = false := by
  simp only [art_P1b_lid3_opTijd, decide_eq_true_eq, decide_eq_false_iff_not]; omega

/-- **De Eerste Kamer kent haar uitslag dezelfde dag**, elk ander orgaan wacht acht dagen. -/
theorem art_P20_wachttijd (o : Vertegenwoordiging) : (art_P20_lid1_vanaf o).dag raad2026 = (if o = .eersteKamer then raad2026.stemming else raad2026.stemming + 8) := by cases o <;> decide

end Wetgeving.Kieswet
