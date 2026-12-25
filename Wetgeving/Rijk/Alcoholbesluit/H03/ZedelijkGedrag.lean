import Basis.Verwijzing
import Basis.Kalender
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.VoorlopigeHechtenis
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Artikelnummer

/-!
# Alcoholbesluit, hoofdstuk 3: eisen aan het zedelijk gedrag van leidinggevenden

Bron: BWBR0045211, toestand 1 januari 2026.
<https://wetten.overheid.nl/BWBR0045211/2026-01-01>

Art. 3.1–3.6, uitvoering van art. 8 lid 2 Alcoholwet.

Keuzes:
* De duur van een straf staat in dagen; een maand is dertig dagen (art. 88 Sr).
* Een uitspraak telt vanaf de dag dat zij onherroepelijk is. De tekst ("binnen de laatste vijf jaar …
  onherroepelijk veroordeeld") laat ook toe de dag van de uitspraak te nemen.
* "Een andere hoofdstraf" (art. 3.4 lid 1) is elke hoofdstraf die geen geldboete is, ook een
  voorwaardelijke: "onvoorwaardelijk" staat in de tekst alleen bij de geldboete. De andere lezing is dat
  voorwaardelijke straffen niet meetellen.
* De bedragen van art. 3.4 zijn die van het besluit zelf. Een aanpassing op grond van lid 5 is niet
  opgezocht.
-/

namespace Wetgeving.Alcoholbesluit

/-! ## De laatste vijf jaar -/

/-- Art. 3.3 lid 4: vanaf welk besluit wordt teruggerekend. -/
@[artikel "3.3" 4]
inductive Art3_3_Besluit where
  /-- a: weigering van de vergunning of van een wijziging van het aanhangsel; de datum is die van de
  beslissing op de aanvraag. -/
  | weigering (beslissing : Datum)
  /-- b: intrekking van de vergunning. -/
  | intrekking (op : Datum)
  deriving DecidableEq, Repr

@[artikel "3.3" 4]
def Art3_3_Besluit.peildag : Art3_3_Besluit → Datum
  | .weigering d | .intrekking d => d

/-- Art. 3.3 lid 4 en 3.6: een gebeurtenis valt binnen de laatste vijf jaar. `detentiedagen` zijn de dagen
sindsdien waarop een onvoorwaardelijke vrijheidsstraf is ondergaan; die tellen niet mee. -/
@[artikel "3.3" 4, artikel "3.6"]
def binnenVijfJaar (b : Art3_3_Besluit) (detentiedagen : Nat) (op : Datum) : Bool :=
  decide (op.nr ≤ b.peildag.nr) && decide (b.peildag.nr ≤ (op.plusJaren 5).nr + detentiedagen)

/-! ## Uitspraken -/

/-- De rechter die veroordeelde. -/
@[artikel "3.3"]
inductive Rechter where
  /-- Art. 3.3 lid 1: in Nederland, Aruba, Curaçao of Sint Maarten. -/
  | koninkrijk
  /-- Art. 3.3 lid 2. -/
  | andere
  deriving DecidableEq, Repr

/-- De voorschriften van art. 3.4 lid 1 onder a–g. -/
@[artikel "3.4" 1]
inductive Art3_4_Voorschrift where
  | alcoholwetOfOpiumwet             -- a
  | accijnsOfDouaneAlcohol           -- b
  /-- c: een artikel van het Wetboek van Strafrecht; `art3_4_lid1_c` zegt welke meetellen. -/
  | strafrecht (artikel : WetboekVanStrafrecht.Artikelnr)
  /-- d: art. 8 en 162 lid 3, en art. 6 jo. 8 of 163 WVW 1994. -/
  | genoemdWegenverkeerswet
  /-- e: art. 1 lid 1 onder a, b en d, 13, 14, 27 en 30b Wet op de kansspelen. -/
  | genoemdKansspelen
  | weerkorpsen                      -- f: art. 2 en 3
  | wapensEnMunitie                  -- g: art. 54 en 55
  deriving DecidableEq, Repr

open WetboekVanStrafrecht in
/-- Art. 3.4 lid 1 onder c: "de artikelen 137c tot en met 137g, 140, 151f, 252, 416, 417, 417bis, 426, 429quater en 453". -/
@[artikel "3.4" 1]
def art3_4_lid1_c : Opsomming := srs!"137c t/m 137g, 140, 151f, 252, 416, 417, 417bis, 426, 429quater, 453"

/-- Art. 3.4 lid 1: telt een overtreding van dit voorschrift mee? -/
@[artikel "3.4" 1]
def Art3_4_Voorschrift.genoemd : Art3_4_Voorschrift → Bool
  | .strafrecht a => art3_4_lid1_c.bevat a
  | _ => true

open WetboekVanStrafrecht in
/-- **Dronken op straat telt niet meer mee.** Het besluit noemt nog art. 453, maar dat artikel is sinds 1 juli 2024 art. 430b. Dronken
de orde verstoren (art. 426) en iemand dronken maken (art. 151f) tellen wel. -/
theorem art3_4_openbareDronkenschap_vergeten :
    (Art3_4_Voorschrift.strafrecht sr!"430b").genoemd = false ∧ (Art3_4_Voorschrift.strafrecht sr!"453").genoemd = true ∧
    (Art3_4_Voorschrift.strafrecht sr!"426").genoemd = true ∧ (Art3_4_Voorschrift.strafrecht sr!"151f").genoemd = true := by
  decide

/-- De opgelegde hoofdstraf, of wat daarmee is gelijkgesteld. -/
@[artikel "3.3", artikel "3.4"]
inductive Straf where
  /-- `tenuitvoerlegging`: bij een voorwaardelijke straf is tenuitvoerlegging bevolen (art. 3.3 lid 3). -/
  | vrijheidsstraf (dagen : Nat) (voorwaardelijk tenuitvoerlegging : Bool)
  /-- Bedrag in euro; zie art. 3.4 lid 3 voor `tenuitvoerlegging`. -/
  | geldboete (euro : Nat) (voorwaardelijk tenuitvoerlegging : Bool)
  | taakstraf
  /-- Art. 3.4 lid 2: betaling van een geldsom ter voorkoming van vervolging. -/
  | transactie (euro : Nat)
  deriving DecidableEq, Repr

/-- Een onherroepelijke afdoening van een strafbaar feit. -/
@[artikel "3.3", artikel "3.4"]
structure Uitspraak where
  onherroepelijkOp : Datum
  rechter : Rechter := .koninkrijk
  straf : Straf
  misdrijf : Bool
  /-- Art. 3.3 lid 2, bij een andere rechter: het misdrijf naar Nederlands recht en zijn strafmaximum in
  maanden. -/
  naarNederlandsRecht : Option (WetboekVanStrafvordering.Art67_Misdrijf × Nat) := none
  /-- Art. 3.4 lid 1: (mede) wegens overtreding van een van deze voorschriften. -/
  voorschrift : Option Art3_4_Voorschrift := none
  deriving DecidableEq, Repr

/-- Art. 3.3 lid 1 en 3: een onvoorwaardelijke vrijheidsstraf van meer dan zes maanden. -/
@[artikel "3.3"]
def Straf.meerDanZesMaandenOnvoorwaardelijk : Straf → Bool
  | .vrijheidsstraf dagen vw tul => decide (6 * 30 < dagen) && (!vw || tul)
  | _ => false

/-- Art. 3.3 lid 1–3: deze uitspraak staat op zichzelf in de weg. -/
@[artikel "3.3"]
def art3_3_teltMee (u : Uitspraak) : Bool :=
  u.misdrijf && u.straf.meerDanZesMaandenOnvoorwaardelijk &&
    match u.rechter with
    | .koninkrijk => true
    | .andere => u.naarNederlandsRecht.any fun (m, maanden) =>
        WetboekVanStrafvordering.art67_lid1_toegelaten m maanden

/-- Art. 3.4 lid 1–3: deze uitspraak telt mee voor "meer dan één". -/
@[artikel "3.4"]
def art3_4_teltMee (u : Uitspraak) : Bool :=
  u.voorschrift.any (·.genoemd) &&
    match u.straf with
    | .geldboete euro vw tul => decide (500 ≤ euro) && (!vw || tul)
    | .transactie euro => decide (375 < euro)
    | .vrijheidsstraf .. | .taakstraf => true

/-! ## Eerdere inrichtingen -/

/-- Art. 3.5 lid 1: wat er met een inrichting is gebeurd waarvan hij leidinggevende was. -/
@[artikel "3.5"]
inductive Art3_5_Maatregel where
  /-- Vergunning ingetrokken op grond van art. 31 lid 1 onder c Alcoholwet. -/
  | ingetrokken
  /-- Gesloten op grond van art. 13b Opiumwet, art. 174 Gemeentewet of een verordening op grond van
  art. 149 Gemeentewet; `minstensEenMaand`: voor ten minste een maand. -/
  | gesloten (minstensEenMaand : Bool)
  deriving DecidableEq, Repr

@[artikel "3.5"]
structure Art3_5_Inrichting where
  maatregel : Art3_5_Maatregel
  /-- De laatste dag waarop hij er leidinggevende was. -/
  leidinggevendeTotEnMet : Datum
  /-- Aannemelijk is dat hem geen verwijt treft. -/
  geenVerwijt : Bool := false
  deriving DecidableEq, Repr

@[artikel "3.5"]
def art3_5_teltMee (i : Art3_5_Inrichting) : Bool :=
  !i.geenVerwijt && match i.maatregel with
    | .ingetrokken => true
    | .gesloten maand => maand

/-! ## De toets -/

/-- Wat van belang is voor het zedelijk gedrag van een leidinggevende. -/
@[artikel "3.1"]
structure Verleden where
  /-- Art. 3.2: ter beschikking gesteld met toepassing van art. 37a Sr. -/
  terBeschikkingGesteld : Bool := false
  uitspraken : List Uitspraak := []
  inrichtingen : List Art3_5_Inrichting := []
  /-- Art. 3.6: dagen detentie in de periode. Het model telt ze bij elke gebeurtenis mee. -/
  detentiedagen : Nat := 0
  /-- Art. 3.1 lid 2: voldoet aan gelijkwaardige eisen van een andere EU-lidstaat of verdragsstaat. -/
  gelijkwaardigeEisenElders : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3.2. -/
@[artikel "3.2"]
def art3_2_voldoet (v : Verleden) : Bool := !v.terBeschikkingGesteld

/-- Art. 3.3. -/
@[artikel "3.3"]
def art3_3_voldoet (v : Verleden) (b : Art3_3_Besluit) : Bool :=
  !v.uitspraken.any fun u => art3_3_teltMee u && binnenVijfJaar b v.detentiedagen u.onherroepelijkOp

/-- Art. 3.4: niet meer dan één uitspraak die meetelt. -/
@[artikel "3.4"]
def art3_4_voldoet (v : Verleden) (b : Art3_3_Besluit) : Bool :=
  decide ((v.uitspraken.filter fun u =>
    art3_4_teltMee u && binnenVijfJaar b v.detentiedagen u.onherroepelijkOp).length ≤ 1)

/-- Art. 3.5. -/
@[artikel "3.5"]
def art3_5_voldoet (v : Verleden) (b : Art3_3_Besluit) : Bool :=
  !v.inrichtingen.any fun i =>
    art3_5_teltMee i && binnenVijfJaar b v.detentiedagen i.leidinggevendeTotEnMet

/-- **Koppelpunt art. 8 lid 2 Alcoholwet.** Art. 3.1: de leidinggevende voldoet aan de eisen van dit
hoofdstuk, of aan gelijkwaardige eisen van een andere staat. -/
@[artikel "3.1"]
def art3_1_voldoet (v : Verleden) (b : Art3_3_Besluit) : Bool :=
  v.gelijkwaardigeEisenElders ||
    (art3_2_voldoet v && art3_3_voldoet v b && art3_4_voldoet v b && art3_5_voldoet v b)

/-- Wie niets op zijn naam heeft, voldoet. -/
theorem art3_1_blanco (b : Art3_3_Besluit) : art3_1_voldoet {} b = true := by
  simp [art3_1_voldoet, art3_2_voldoet, art3_3_voldoet, art3_4_voldoet, art3_5_voldoet]

/-- Eén boete van € 500 wegens de Alcoholwet mag; een tweede niet. Na vijf jaar telt een uitspraak niet
meer mee, tenzij de termijn door detentie is verlengd. -/
example :
    let boete (d : Datum) : Uitspraak :=
      { onherroepelijkOp := d, straf := .geldboete 500 false false, misdrijf := false,
        voorschrift := some .alcoholwetOfOpiumwet }
    let b : Art3_3_Besluit := .weigering ⟨2024, 2, 9⟩
    art3_1_voldoet { uitspraken := [boete ⟨2022, 5, 1⟩] } b = true ∧
    art3_1_voldoet { uitspraken := [boete ⟨2022, 5, 1⟩, boete ⟨2023, 5, 1⟩] } b = false ∧
    art3_1_voldoet { uitspraken := [boete ⟨2019, 2, 8⟩, boete ⟨2023, 5, 1⟩] } b = true ∧
    art3_1_voldoet { uitspraken := [boete ⟨2019, 2, 8⟩, boete ⟨2023, 5, 1⟩], detentiedagen := 30 } b
      = false := by decide +kernel

/-- Een vrijheidsstraf van precies zes maanden staat niet in de weg, een langere wel. -/
example :
    let v (dagen : Nat) : Verleden := { uitspraken :=
      [{ onherroepelijkOp := ⟨2023, 1, 1⟩, straf := .vrijheidsstraf dagen false false, misdrijf := true }] }
    art3_1_voldoet (v 180) (.intrekking ⟨2024, 2, 9⟩) = true ∧
    art3_1_voldoet (v 181) (.intrekking ⟨2024, 2, 9⟩) = false := by decide +kernel

end Wetgeving.Alcoholbesluit
