import Wetgeving.Rijk.Gemeentewet.H02.Vergadering
import Wetgeving.Rijk.Provinciewet.H02.Samenstelling

/-!
# Provinciewet, hoofdstuk II: de vergadering van provinciale staten (art. 9 en 17–33)

Bron: BWBR0005645, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0005645/2026-07-01>

De tekst lijkt sterk op die voor de gemeenteraad. De feiten (een oproeping, een stemming, een band met het onderwerp) zijn dus dezelfde begrippen als in
de Gemeentewet, maar de regels staan hier zoals de Provinciewet ze geeft. `Samenhang/Gemeentewet.lean` bewijst waar de twee gelijk zijn. Het grote
verschil is art. 23 lid 2: een tiende in plaats van een vijfde. Art. 57 en 60 lid 3 staan hier naast art. 22 en 23.
-/

namespace Wetgeving.Provinciewet

/-! ## Art. 9 en 17–21: voorzitter, oproeping en opening -/

/-- Art. 9: de commissaris van de Koning is voorzitter van provinciale staten. Lid is hij niet (art. 13 lid 1 onder g). -/
@[artikel "9"]
def art9_voorzitter : Orgaan := .commissaris

/-- Art. 17: moeten provinciale staten vergaderen? Als zij dat besloten, als de commissaris het nodig vindt, of als een vijfde van "het aantal leden waaruit
provinciale staten bestaan" erom vraagt, schriftelijk en met redenen. -/
@[artikel "17" 1, artikel "17" 2]
def art17_vergadert (statenleden : Nat) : Gemeentewet.Art17_Aanleiding → Bool
  | .eigenBesluit | .burgemeester => true
  | .verzoek leden schriftelijkMetRedenen => schriftelijkMetRedenen && decide (statenleden ≤ 5 * leden)

/-- Art. 18: de eerste vergadering in nieuwe samenstelling is op de dag waarop de oude leden aftreden. -/
@[artikel "18"]
def art18_eersteVergadering (aftredenOudeLeden : Dag) : Dag := aftredenOudeLeden

/-- Art. 19 lid 1 en 2: elk lid is schriftelijk opgeroepen, en tegelijk zijn dag, tijdstip en plaats openbaar gemaakt en liggen de stukken ter inzage,
zonder de geheime informatie. -/
@[artikel "19" 1, artikel "19" 2]
def art19_inOrde (o : Gemeentewet.Oproeping) : Bool :=
  o.schriftelijk && o.openbaarGemaakt && o.stukkenTerInzage && (!o.geheimeInformatie || o.geheimWeggelaten)

/-- Art. 20 lid 1: "meer dan de helft van het aantal zitting hebbende leden". -/
@[artikel "20" 1]
def art20_quorum (zitting aanwezig : Nat) : Bool := decide (zitting < 2 * aanwezig)

/-- Art. 20 lid 2: de nieuwe vergadering is ten minste vierentwintig uur na het bezorgen van de oproeping, die naar art. 20 verwijst. In uren. -/
@[artikel "20" 2]
def art20_lid2_nieuweVergadering (bezorgd aanvang : Nat) (verwijstNaarArt20 : Bool) : Bool := verwijstNaarArt20 && decide (bezorgd + 24 ≤ aanvang)

/-- Art. 20 lid 1 en 3: mag het onderwerp worden behandeld? In de tweede vergadering vervalt het quorum voor de onderwerpen van de eerste. -/
@[artikel "20" 1, artikel "20" 3]
def art20_magBehandelen (tweedeVergadering onderwerpVanEerste : Bool) (zitting aanwezig : Nat) : Bool :=
  (tweedeVergadering && onderwerpVanEerste) || art20_quorum zitting aanwezig

/-- In de kleinste staten zijn er twintig leden nodig om te openen; acht kunnen een vergadering afdwingen. In de tweede vergadering kan het met één lid. -/
theorem art20_kleinsteStaten : art20_quorum 39 20 = true ∧ art20_quorum 39 19 = false ∧ art17_vergadert 39 (.verzoek 8 true) = true ∧
    art17_vergadert 39 (.verzoek 7 true) = false ∧ art17_vergadert 39 (.verzoek 8 false) = false ∧ art20_magBehandelen true true 39 1 = true ∧
    art20_magBehandelen true false 39 19 = false ∧ art20_magBehandelen false true 39 19 = false := by decide

/-- Art. 21: wie mee mag praten. De commissaris heeft het recht (lid 1); een gedeputeerde heeft toegang en kan meepraten (lid 2), en kan worden
uitgenodigd (lid 3). -/
@[artikel "21" 1, artikel "21" 2, artikel "21" 3]
def art21_magBeraadslagen : Orgaan → Bool
  | .commissaris | .gedeputeerdeStaten | .staten => true

/-- Alle drie de organen kunnen in de staten het woord voeren; stemmen kan alleen een statenlid, want art. 13 sluit de andere twee uit. -/
theorem art21_nietStemmen (o : Orgaan) : art21_magBeraadslagen o = true ∧ onverenigbaar .statenlid (.commissaris true) = true ∧
    onverenigbaar .statenlid (.gedeputeerde true) = true := by cases o <;> decide

/-! ## Art. 22 en 57: onschendbaarheid -/

/-- Art. 22 en 57: is wie aan de beraadslaging deelneemt beschermd voor wat hij zei of schriftelijk overlegde? `plaats`: de vergadering van provinciale
staten (`raad`) of van gedeputeerde staten (`college`). Voor gedeputeerde staten noemt art. 57 het getuigenis niet. -/
@[artikel "22", artikel "57"]
def onschendbaar (neemtDeelAanBeraadslaging : Bool) (plaats : Gemeentewet.Uitlatingsplaats) (a : Gemeentewet.Aanspraak) : Bool :=
  match plaats with
  | .raad => neemtDeelAanBeraadslaging
  | .college => neemtDeelAanBeraadslaging && a != .getuigenis
  | .elders => false

vereist WetboekVanBurgerlijkeRechtsvordering art "165" lid 1 voor onschendbaar omdat "de plicht om te getuigen"

/-! ## Art. 23–26: openbaarheid en orde -/

/-- Art. 23 lid 2: de deuren gaan dicht als "ten minste een tiende" van wie de presentielijst tekende het vraagt, of als de voorzitter het nodig vindt. -/
@[artikel "23" 2]
def art23_lid2_deurenDicht (getekend verzoekers : Nat) (voorzitterOordeeltNodig : Bool) : Bool :=
  decide (getekend ≤ 10 * verzoekers) && decide (0 < verzoekers) || voorzitterOordeeltNodig

/-- Art. 23 lid 1–3: is de vergadering besloten? Dat beslissen provinciale staten zelf, nadat de deuren dicht zijn. -/
@[artikel "23" 1, artikel "23" 2, artikel "23" 3]
def art23_besloten (deurenDicht statenBeslissenBesloten : Bool) : Bool := deurenDicht && statenBeslissenBesloten

/-- **Vier van de 39 statenleden kunnen de deuren laten sluiten**, maar niet dicht houden. In een raad van 39 leden zijn er acht nodig. -/
theorem art23_tiende : art23_lid2_deurenDicht 39 4 false = true ∧ art23_lid2_deurenDicht 39 3 false = false ∧ art23_lid2_deurenDicht 0 0 false = false ∧
    Gemeentewet.art23_lid2_deurenDicht 39 7 false = false ∧ Gemeentewet.art23_lid2_deurenDicht 39 8 false = true ∧
    art23_besloten (art23_lid2_deurenDicht 39 4 false) false = false ∧ ∀ g v, art23_lid2_deurenDicht g v true = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun g v => by simp [art23_lid2_deurenDicht]⟩

/-- Art. 23 lid 4: over een besloten vergadering geldt geheimhouding, tot provinciale staten haar opheffen. -/
@[artikel "23" 4]
def art23_lid4_geheimhouding (besloten opgeheven : Bool) : Bool := besloten && !opgeheven

/-- Art. 23 lid 5: het aparte verslag van een besloten vergadering is pas openbaar als de geheimhouding is opgeheven. -/
@[artikel "23" 5]
def art23_lid5_verslagOpenbaar (besloten opgeheven : Bool) : Bool := !art23_lid4_geheimhouding besloten opgeheven

/-- Art. 23 lid 6 en 60 lid 3: de besluitenlijst wordt openbaar, behalve bij geheimhouding of strijd met het openbaar belang. -/
@[artikel "23" 6, artikel "60" 3]
def besluitenlijstOpenbaar (geheimhouding strijdMetOpenbaarBelang : Bool) : Bool := !geheimhouding && !strijdMetOpenbaarBelang

/-- Art. 24: over toelating van leden, begroting en jaarrekening, belastingen en de benoeming of het ontslag van gedeputeerden kan nooit besloten worden
vergaderd. -/
@[artikel "24"]
def art24_magBesloten : Gemeentewet.Art24_Onderwerp → Bool
  | .toelatingNieuweLeden | .begrotingOfJaarrekening | .invoerenWijzigenAfschaffenBelasting | .benoemingOfOntslagWethouder => false
  | .ander => true

/-- Art. 26 lid 1 en 2: de voorzitter kan een toehoorder bij herhaalde verstoring ten hoogste drie maanden weren. -/
@[artikel "26" 1, artikel "26" 2]
def art26_toehoorderGeweerdTot (verstoord herhaald : Bool) (vanaf : Dag) (maanden : Nat) : Option Dag :=
  if verstoord && herhaald && decide (maanden ≤ 3) then some (Kalender.maandenLater vanaf maanden) else none

/-- Art. 26 lid 3: een lid kan alleen door provinciale staten worden verwijderd, op voorstel van de voorzitter en zonder beraadslaging; voor ten hoogste
drie maanden pas bij herhaling. -/
@[artikel "26" 3]
def art26_lid3_lidGeweerd (belemmert voorstelVoorzitter statenNemenAan zonderBeraadslaging herhaald : Bool) (maanden : Nat) : Bool :=
  belemmert && voorstelVoorzitter && statenNemenAan && zonderBeraadslaging && (maanden == 0 || (herhaald && decide (maanden ≤ 3)))

/-! ## Art. 28: niet meestemmen -/

/-- Art. 28 lid 1, 4 en 5: moet het lid zich onthouden van beraadslaging en stemming? Bij de toelating na een periodieke verkiezing niet. -/
@[artikel "28" 1, artikel "28" 4, artikel "28" 5]
def art28_moetOnthouden (b : Gemeentewet.Art28_Band) : Bool :=
  !b.toelatingNaPeriodiekeVerkiezing && (b.persoonlijk || b.vertegenwoordiger || b.rekeningVanEigenLichaam || b.kandidaatOpVoordracht)

/-- Art. 28 lid 2: art. 2:4 Awb (geen vooringenomenheid) geldt niet voor beraadslaging en stemming; alleen lid 1 telt. -/
@[artikel "28" 2]
def art28_lid2_magMeestemmen (b : Gemeentewet.Art28_Band) (_awb : Awb.Art2_4_Medewerker) : Bool := !art28_moetOnthouden b

/-- Een statenlid met een belang dat niet onder lid 1 valt, stemt gewoon mee, ook waar art. 2:4 Awb een ambtenaar zou weren. -/
theorem art28_awbNietVanBelang : ∃ m : Awb.Art2_4_Medewerker, Awb.art2_4_nageleefd false [m] = false ∧ art28_lid2_magMeestemmen {} m = true ∧
    art28_lid2_magMeestemmen { persoonlijk := true } m = false := ⟨⟨true, true⟩, by decide⟩

/-! ## Art. 29–32: stemmen -/

/-- Art. 28 lid 3: wie een stembriefje inlevert, neemt deel, ook als het niet goed is ingevuld. -/
@[artikel "28" 3]
def deelgenomen (s : Gemeentewet.Stemming) : Nat := s.voor + s.tegen + s.onbehoorlijk

/-- Art. 29: de stemming is geldig als meer dan de helft van de leden die mogen meestemmen, heeft deelgenomen. Lid 2 zondert een tweede stemming en de tweede
vergadering uit. -/
@[artikel "29" 1, artikel "29" 2]
def art29_geldig (s : Gemeentewet.Stemming) (uitzondering : Option Gemeentewet.Art29_Uitzondering := none) : Bool :=
  uitzondering.isSome || decide (s.zitting - s.onthouden < 2 * deelgenomen s)

/-- Art. 30: de volstrekte meerderheid "van hen die een stem hebben uitgebracht"; een niet behoorlijk ingevuld briefje is geen stem. -/
@[artikel "30" 1, artikel "30" 2]
def art30_meerderheid (s : Gemeentewet.Stemming) : Bool := decide (s.voor + s.tegen < 2 * s.voor)

/-- Art. 32 lid 6: voltallig als alle leden "waaruit provinciale staten bestaan", behalve wie zich moest onthouden, een stem hebben uitgebracht. -/
@[artikel "32" 6]
def art32_lid6_voltallig (s : Gemeentewet.Stemming) : Bool := s.voor + s.tegen + s.onthouden == s.leden

/-- Art. 29–32: de uitkomst van een stemming over een zaak. Staken de stemmen, dan volgt uitstel; in een voltallige of opnieuw belegde vergadering is het
voorstel niet aangenomen. -/
@[artikel "29" 1, artikel "30" 1, artikel "32" 4, artikel "32" 5]
def art32_uitkomst (s : Gemeentewet.Stemming) (opnieuwBelegd : Bool := false) (uitzondering : Option Gemeentewet.Art29_Uitzondering := none) :
    Gemeentewet.Uitkomst :=
  if !art29_geldig s uitzondering then .ongeldig
  else if art30_meerderheid s then .aangenomen
  else if s.voor == s.tegen && !opnieuwBelegd && !art32_lid6_voltallig s then .uitgesteld
  else .nietAangenomen

/-- Art. 32 lid 3: zonder verzoek om stemming is het voorstel aangenomen. -/
@[artikel "32" 3]
def art32_lid3_uitkomst (stemmingGevraagd : Option Gemeentewet.Stemming) : Gemeentewet.Uitkomst := (stemmingGevraagd.map (art32_uitkomst ·)).getD .aangenomen

/-- Art. 32 lid 1 en 2: vraagt de voorzitter of één lid erom, dan moet ieder aanwezig lid dat mag stemmen, hoofdelijk en mondeling voor of tegen stemmen. -/
@[artikel "32" 1, artikel "32" 2]
def art32_moetStemmen (voorzitterOfLidVerlangtHoofdelijk aanwezig moetOnthouden : Bool) : Bool := voorzitterOfLidVerlangtHoofdelijk && aanwezig && !moetOnthouden

/-- Met voltallige staten en zonder onthoudingen kunnen de stemmen niet staken: het aantal leden van art. 8 is altijd oneven. -/
theorem art32_voltalligGeenStaking (s : Gemeentewet.Stemming) (inwoners : Nat) (h : s.leden = art8_lid1_statenleden inwoners)
    (hv : art32_lid6_voltallig s = true) (ho : s.onthouden = 0) : s.voor ≠ s.tegen := by
  have h8 := art8_oneven inwoners
  simp only [art32_lid6_voltallig, beq_iff_eq] at hv
  omega

/-- Art. 31 lid 1: stemmen over personen voor benoemingen, voordrachten of aanbevelingen is geheim. -/
@[artikel "31" 1]
def art31_lid1_geheim (overPersonen : Bool) : Bool := overPersonen

/-- Art. 31 lid 2 en 3: staken de stemmen bij een beperkte keuze, dan volgt een herstemming in dezelfde vergadering, en daarna het lot. -/
@[artikel "31" 2, artikel "31" 3]
def art31_vervolg (stemmenStaken isHerstemming : Bool) : Gemeentewet.Personenuitkomst :=
  match stemmenStaken, isHerstemming with
  | false, _ => .gekozen
  | true, false => .herstemming
  | true, true => .lot

/-! ## Art. 32a en 33: stukken en ondersteuning -/

/-- Art. 32a: een stuk van provinciale staten is ondertekend door de commissaris, of bij verhindering door wie hem volgens art. 75 als voorzitter vervangt, en
medeondertekend door de griffier. Mag de griffie tekenen, dan blijft medeondertekening achterwege. -/
@[artikel "32a" 1, artikel "32a" 2]
def art32a_geldig : Gemeentewet.Raadsondertekening → Bool
  | .burgemeesterOfVervanger medeondertekendDoorGriffier => medeondertekendDoorGriffier
  | .opgedragen statenStondenToe aanGriffie => statenStondenToe && aanGriffie

/-- Art. 33 lid 1 en 2: ambtelijke bijstand voor provinciale staten en ieder lid, ondersteuning voor de groeperingen. -/
@[artikel "33" 1, artikel "33" 2]
def art33_recht (v : Gemeentewet.Hulpvrager) : Gemeentewet.Hulp → Bool
  | .ambtelijkeBijstand => v != .groepering
  | .ondersteuning => v == .groepering

/-- Art. 33 lid 3: de verplichte verordening regelt beide, en voor ondersteuning ook besteding en verantwoording. -/
@[artikel "33" 3]
def art33_lid3_verordeningVolledig (bijstand ondersteuning besteding verantwoording : Bool) : Bool := bijstand && ondersteuning && besteding && verantwoording

end Wetgeving.Provinciewet
