import Wetgeving.Rijk.WetboekVanStrafvordering.Boek6.Algemeen

/-!
# Wetboek van Strafvordering, Boek 6, hoofdstuk 3: taakstraffen, aanwijzingen en toezicht (art. 6:3:1–6:3:15)

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024. Een maand is dertig dagen (art. 136).
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Art. 6:3:1: de taakstraf moet af zijn binnen achttien maanden na het vonnis, negen na de strafbeschikking; detentie en ongeoorloofde afwezigheid
verlengen de termijn. -/
@[artikel "6:3:1" 1, artikel "6:3:1" 2]
def art6_3_1_voltooienTot (onherroepelijk : Dag) (strafbeschikking : Bool) (dagenVast : Nat) : Dag :=
  uitersteDag onherroepelijk (art136_maand (if strafbeschikking then 9 else 18) + dagenVast)

/-- Art. 6:3:2: het openbaar ministerie kan het soort werk wijzigen, zo dicht mogelijk bij het vonnis, met betekende kennisgeving. -/
@[artikel "6:3:2" 1, artikel "6:3:2" 2, artikel "6:3:9" 2]
def art6_3_2_wijzigen (kanNietZoalsOpgelegd : Bool) : Bool := kanNietZoalsOpgelegd

/-- Hoe een taakstraf misliep (art. 6:3:3 lid 1 en 6:3:10 lid 1). -/
@[artikel "6:3:3" 1, artikel "6:3:10" 1]
structure MislukteTaakstraf where
  nietBegonnen : Bool := false
  identiteitGeweigerd : Bool := false
  /-- Naar het oordeel van het openbaar ministerie. -/
  nietBehoorlijk : Bool := false
  /-- Uitzonderlijke omstandigheden van na het vonnis die omzetting zeer onbillijk maken. -/
  onbillijk : Bool := false
  deriving DecidableEq, Repr

/-- **Art. 6:3:3 lid 1: volgt vervangende hechtenis?** Het openbaar ministerie past haar toe; de rechter komt er pas bij na bezwaar (art. 6:6:23). Art. 22b
lid 2 Sr sluit na zo'n omzetting een nieuwe taakstraf voor een soortgelijk misdrijf uit. -/
@[artikel "6:3:3" 1, artikel "6:3:10" 1]
def MislukteTaakstraf.omgezet (m : MislukteTaakstraf) : Bool := (m.nietBegonnen || m.identiteitGeweigerd || m.nietBehoorlijk) && !m.onbillijk

/-- Art. 6:3:3 lid 2 en 3 en 6:3:10 lid 2 en 4: gewerkte uren gaan er naar evenredigheid af, naar boven afgerond. -/
@[artikel "6:3:3" 2, artikel "6:3:3" 3, artikel "6:3:10" 2, artikel "6:3:10" 4]
def art6_3_3_hechtenis (dagen uren gewerkt : Nat) : Nat := evenredigeRest dagen uren gewerkt

/-- **Eén uur te weinig is een dag cel.** Van 240 uren met 120 dagen vervangende hechtenis zijn er 239 gewerkt. -/
theorem art6_3_3_eenUur : art6_3_3_hechtenis 120 240 239 = 1 ∧ art6_3_3_hechtenis 120 240 240 = 0 := by decide

/-- Art. 6:3:4 en 6:3:11: wijzigen of omzetten kan tot drie maanden na afloop van de termijn. -/
@[artikel "6:3:4", artikel "6:3:11"]
def art6_3_4_beslissenTot (afloop : Dag) : Dag := uitersteDag afloop (art136_maand 3)

/-- Art. 6:3:5 en 6:3:6: bericht als de taak goed is verricht; nadere regels zijn verplicht. -/
@[artikel "6:3:5", artikel "6:3:6"]
def art6_3_5_bericht (behoorlijkVerricht : Bool) : Bool := behoorlijkVerricht

/-- Art. 6:3:7: de termijn van een gedragsaanwijzing kan langer; blijkt binnen drie jaar dat te veel voordeel is ontnomen, dan gaat het verschil terug. -/
@[artikel "6:3:7" 1, artikel "6:3:7" 2]
def art6_3_7_terug (betaald werkelijkVoordeel : Nat) (binnenDrieJaar : Bool) : Nat := if binnenDrieJaar then betaald - werkelijkVoordeel else 0

/-! ## Jeugd (art. 6:3:8–6:3:13) -/

/-- Art. 6:3:8: hoogstens negen maanden tot en met honderd uren, daarboven achttien maanden. -/
@[artikel "6:3:8" 1, artikel "6:3:8" 2]
def art6_3_8_termijn (uren : Nat) : Nat := art136_maand (if uren ≤ 100 then 9 else 18)

/-- Een jeugdige krijgt nooit langer de tijd dan een volwassene na een vonnis. -/
theorem art6_3_8_nietLanger (uren : Nat) : art6_3_8_termijn uren ≤ art136_maand 18 := by
  simp only [art6_3_8_termijn, art136_maand]; split <;> omega

/-- Art. 6:3:9: de raad voor de kinderbescherming bereidt voor en ondersteunt; een wijziging pas na horen van raad en veroordeelde. -/
@[artikel "6:3:9" 1, artikel "6:3:9" 2]
def art6_3_9_wijzigen (kanNietZoalsOpgelegd raadGehoord veroordeeldeGehoord : Bool) : Bool :=
  art6_3_2_wijzigen kanNietZoalsOpgelegd && raadGehoord && veroordeeldeGehoord

/-- Wat een jeugdige in plaats van de taakstraf krijgt. -/
@[artikel "6:3:10" 1, artikel "6:3:10" 3]
inductive VervangendVoorJeugd where
  | jeugddetentie
  | hechtenis
  deriving DecidableEq, Repr

/-- Art. 6:3:10 lid 3: jeugddetentie, of hechtenis als hij bij aanvang achttien is en het vonnis dat bepaalt. Art. 77we Sr verwijst hiernaar. -/
@[artikel "6:3:10" 3]
def art6_3_10_vorm (leeftijdBijAanvang : Nat) (vonnisBepaalt : Bool) : VervangendVoorJeugd :=
  if 18 ≤ leeftijdBijAanvang && vonnisBepaalt then .hechtenis else .jeugddetentie

/-- **Een minderjarige zit nooit vervangende hechtenis uit**, wat het vonnis ook zegt. -/
theorem art6_3_10_minderjarig (l : Nat) (h : l < 18) (b : Bool) : art6_3_10_vorm l b = .jeugddetentie := by
  have : ¬ 18 ≤ l := by omega
  simp [art6_3_10_vorm, this]

/-- Art. 6:3:12 en 6:3:13: de gedragsmaatregel begint als de uitspraak uitvoerbaar is en staat stil bij detentie; de jeugdhulpinstelling begeleidt, vanaf
zestien jaar kan de reclassering dat doen. -/
@[artikel "6:3:12" 1, artikel "6:3:12" 2, artikel "6:3:12" 3, artikel "6:3:12" 4, artikel "6:3:13" 1, artikel "6:3:13" 2]
def art6_3_12_reclassering (leeftijd : Nat) (rechterBepaalt : Bool) : Bool := decide (16 ≤ leeftijd) && rechterBepaalt

/-! ## Toezicht en aanhouding (art. 6:3:14 en 6:3:15) -/

/-- Waarop het openbaar ministerie toeziet (art. 6:3:14 lid 1). -/
@[artikel "6:3:14" 1]
inductive Toezichtvoorwerp where
  /-- a, 1° tot en met 7° -/ | voorwaarde
  /-- b -/ | gedragsmaatregelOfAanwijzing
  /-- c: alleen als de rechter toezicht opdroeg. -/ | beroepsverbod (opgedragen : Bool)
  deriving DecidableEq, Repr

@[artikel "6:3:14" 1, artikel "6:3:14" 2, artikel "6:3:14" 5]
def Toezichtvoorwerp.onderToezicht : Toezichtvoorwerp → Bool
  | .beroepsverbod opgedragen => opgedragen
  | _ => true

/-- Art. 6:3:14 lid 3 en 4: meewerken is verplicht, ook aan huisbezoek; de instelling meldt niet-naleving, niet-meewerken en gevaar onverwijld. -/
@[artikel "6:3:14" 3, artikel "6:3:14" 4]
def art6_3_14_melden (nietNageleefd werktNietMee veiligheidEist : Bool) : Bool := nietNageleefd || werktNietMee || veiligheidEist

/-- Art. 6:3:15: aanhouden kan bij een ernstig vermoeden van overtreding of om de veiligheid, als vrijheidsbeneming door de rechter te verwachten is; bij
spoed door de hulpofficier. Over een tbs-gestelde met proefverlof beslist de minister. -/
@[artikel "6:3:15" 1, artikel "6:3:15" 2, artikel "6:3:15" 3, artikel "6:3:15" 4]
def art6_3_15_aanhouden (ernstigVermoeden veiligheidEist vrijheidsbenemingAannemelijk : Bool) : Bool :=
  (ernstigVermoeden || veiligheidEist) && vrijheidsbenemingAannemelijk

end Wetgeving.WetboekVanStrafvordering
