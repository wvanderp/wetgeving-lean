import Basis.Verwijzing
import Wetgeving.Rijk.Wegenwet.H02.Openbaarheid
import Basis.Tijd

/-!
# Telecommunicatiewet, hoofdstuk 5: kabels in openbare gronden (art. 1.1, 5.1, 5.2, 5.4, 5.6, 5.15, 5.16)

Bron: BWBR0009950, toestand 15 augustus 2026 (`BWBR0009950_2026-08-15_0.xml` uit de
BWB-repository). Hoofdstuk 5 en deze begrippen luiden hetzelfde als op 1 januari 2024.
<https://wetten.overheid.nl/BWBR0009950/2026-08-15>

APV 2:11 lid 3 en 5:24 lid 4 wijken voor situaties waarin wordt voorzien door "het bepaalde bij
of krachtens de Telecommunicatiewet". De toelichting bij 2:11 bedoelt de aanleg van kabels van
aanbieders van openbare netwerken: die hebben geen APV-vergunning nodig, maar een
instemmingsbesluit (art. 5.4). `art5_4_voorziet` rekent dat uit de feiten uit.
-/

namespace Wetgeving.Telecommunicatiewet

/-! ## Art. 1.1: begrippen -/

/-- Een elektronisch communicatienetwerk, voor zover art. 1.1 en 5.16 het nodig hebben. -/
structure Netwerk where
  /-- Een transmissiesysteem waarmee signalen worden overgebracht (elektronisch
  communicatienetwerk). -/
  brengtSignalenOver : Bool := true
  /-- Geheel of hoofdzakelijk gebruikt om openbare elektronische communicatiediensten aan te
  bieden. -/
  openbareDiensten : Bool := false
  /-- Bestemd voor het verspreiden van programma's aan het publiek. -/
  programmasAanPubliek : Bool := false
  /-- Art. 5.16: door de minister aangewezen en geheel of hoofdzakelijk gebruikt voor publieke
  taken. -/
  aangewezenPubliekeTaken : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1.1: openbaar elektronisch communicatienetwerk. -/
@[artikel "1.1"]
def art1_1_openbaarNetwerk (n : Netwerk) : Bool :=
  n.brengtSignalenOver && (n.openbareDiensten || n.programmasAanPubliek)

/-- Art. 5.16: voor hoofdstuk 5 telt een aangewezen netwerk voor publieke taken mee. -/
@[artikel "5.16"]
def art5_16_netwerkHoofdstuk5 (n : Netwerk) : Bool :=
  art1_1_openbaarNetwerk n || (n.brengtSignalenOver && n.aangewezenPubliekeTaken)

/-- Wat er wordt gelegd of geplaatst. -/
inductive Voorwerp where
  /-- Fysieke geleidingsdraden voor de rechtstreekse overdracht van signalen tussen punten. -/
  | geleidingsdraden
  /-- Ondergronds ondersteuningswerk, beschermingswerk of signaalinrichting bij zulke draden. -/
  | bijbehorendWerk
  /-- Ondergronds ondersteunings- of beschermingswerk zonder draden (lege mantelbuis).
  `voorOpenbaarNetwerk`: aangelegd met het oogmerk deel te gaan uitmaken van een openbaar
  netwerk (art. 5.15). -/
  | leegWerk (voorOpenbaarNetwerk : Bool)
  /-- Iets anders, bijv. een antennemast, waterleiding of rioolbuis. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 1.1: kabels. De inrichtingen voor de verbinding met gebouwen (slot van de definitie)
vallen onder `bijbehorendWerk`. -/
@[artikel "1.1"]
def art1_1_kabel : Voorwerp → Bool
  | .geleidingsdraden | .bijbehorendWerk => true
  | _ => false

/-- Art. 5.15: hoofdstuk 5 geldt ook voor lege buizen met dat oogmerk. -/
@[artikel "5.15"]
def art5_15_kabelHoofdstuk5 (v : Voorwerp) : Bool :=
  art1_1_kabel v || v == .leegWerk true

/-- De plaats van het werk. -/
inductive Grond where
  /-- Onder a: een weg, of een daartoe behorende stoep, glooiing, berm, sloot, brug, viaduct,
  tunnel, duiker, beschoeiing of ander werk. Openbaar als de weg openbaar is; dat bepaalt de
  Wegenwet. -/
  | weg (w : Wegenwet.Weg)
  /-- Onder b: water met de daartoe behorende bruggen, plantsoenen, pleinen en andere plaatsen. -/
  | water (toegankelijkVoorEenieder : Bool)
  | overig
  deriving DecidableEq, Repr

/-- Art. 1.1: openbare gronden. De eis "voor eenieder toegankelijk" lezen we als eis aan alles
onder b, dus ook aan het water zelf. De wet definieert "openbare weg" niet; we volgen de
Wegenwet. -/
@[artikel "1.1"]
def art1_1_openbareGronden : Grond → Bool
  | .weg w => Wegenwet.openbareWeg w
  | .water t => t
  | .overig => false

/-! ## Art. 5.1, 5.2 en 5.4: aanbieder, gedoogplicht en instemming -/

/-- Handelingen met kabels. -/
inductive Handeling where
  | aanleg
  | instandhouding
  | opruiming
  /-- Iets anders dan werk aan kabels. -/
  | andere
  deriving DecidableEq, Repr

/-- Feiten over kabelwerk. -/
structure Kabelwerk where
  netwerk : Netwerk
  voorwerp : Voorwerp
  handeling : Handeling
  grond : Grond
  /-- Art. 5.1: de uitvoerder biedt het netwerk aan, of legt in eigen naam en voor eigen
  rekening kabels ten dienste van zo'n netwerk aan, houdt ze in stand en ruimt ze op. -/
  aanbieder : Bool
  /-- Art. 5.6: spoedeisend door een ernstige belemmering of storing van de communicatie. -/
  spoedeisendeStoring : Bool := false
  /-- Art. 5.6 lid 5: de raad heeft het gebied om veiligheidsredenen van art. 5.6 uitgesloten. -/
  gebiedUitgesloten : Bool := false
  deriving DecidableEq, Repr

/-- Kabelwerk in de zin van hoofdstuk 5: kabels ten dienste van een openbaar netwerk. -/
def Kabelwerk.hoofdstuk5 (k : Kabelwerk) : Bool :=
  art5_16_netwerkHoofdstuk5 k.netwerk && art5_15_kabelHoofdstuk5 k.voorwerp && k.handeling != .andere

/-- Art. 5.2 lid 1: rechthebbende en beheerder moeten het kabelwerk in en op openbare gronden
gedogen. -/
@[artikel "5.2" 1]
def art5_2_lid1_gedogen (k : Kabelwerk) : Bool :=
  k.hoofdstuk5 && art1_1_openbareGronden k.grond

/-- Art. 5.4 lid 1 (en 5.6): de wet regelt het werk van een aanbieder in of op openbare gronden.
Dit is het koppelpunt voor APV 2:11 lid 3 en 5:24 lid 4 ("situaties waarin wordt voorzien door
het bepaalde bij of krachtens de Telecommunicatiewet"). -/
@[artikel "5.4" 1]
def art5_4_voorziet (k : Kabelwerk) : Bool :=
  art5_2_lid1_gedogen k && k.aanbieder

/-- Welke procedure de aanbieder moet volgen. -/
inductive Procedure where
  /-- Art. 5.4 lid 1: schriftelijke melding aan en instemming van burgemeester en wethouders. -/
  | instemming
  /-- Art. 5.6 lid 1 en 2: melding vooraf aan de gedoogplichtige en de burgemeester. -/
  | meldingBurgemeester
  deriving DecidableEq, Repr

/-- Art. 5.6 lid 1: alleen de instandhouding van kabels valt onder de spoedregeling. -/
@[artikel "5.6" 1]
def art5_6_spoed (k : Kabelwerk) : Bool :=
  k.spoedeisendeStoring && k.handeling == .instandhouding && !k.gebiedUitgesloten

/-- Art. 5.4 en 5.6: de procedure voor het werk, of `none` buiten hoofdstuk 5 § 5.1.2. -/
@[artikel "5.4"]
def art5_4_procedure (k : Kabelwerk) : Option Procedure :=
  if art5_4_voorziet k then
    some (if art5_6_spoed k then .meldingBurgemeester else .instemming)
  else none

/-- Wat de aanbieder heeft gedaan. -/
structure Stappen where
  schriftelijkGemeldBijCollege : Bool := false
  instemmingCollege : Bool := false
  gemeldBijGedoogplichtige : Bool := false
  gemeldBijBurgemeester : Bool := false
  deriving DecidableEq, Repr

/-- Art. 5.4 lid 1 en 5.6 lid 1 en 2: de aanbieder mag met het werk beginnen. -/
@[artikel "5.4"]
def art5_4_magBeginnen (k : Kabelwerk) (s : Stappen) : Bool :=
  match art5_4_procedure k with
  | some .instemming => s.schriftelijkGemeldBijCollege && s.instemmingCollege
  | some .meldingBurgemeester => s.gemeldBijGedoogplichtige && s.gemeldBijBurgemeester
  | none => false

/-- Art. 5.4 lid 2: beslistermijn in dagen vanaf de ontvangst van de melding: acht weken, te
verlengen met ten hoogste acht weken. -/
@[artikel "5.4" 2]
def art5_4_lid2_beslistermijn (verlengingWeken : Nat) : Nat :=
  weken (8 + min verlengingWeken 8)

/-- De beslistermijn is nooit langer dan zestien weken. -/
theorem art5_4_lid2_ten_hoogste (n : Nat) : art5_4_lid2_beslistermijn n ≤ weken 16 := by
  simp only [art5_4_lid2_beslistermijn, weken]; omega

/-- Art. 5.4 lid 2: gronden voor voorschriften in het instemmingsbesluit. -/
@[artikel "5.4" 2]
inductive Art5_4_Reden where
  | openbareOrde
  | veiligheid
  | overlast
  | bereikbaarheid
  | ondergrondseOrdening
  deriving DecidableEq, Repr

/-! ## Stellingen -/

/-- Of de wet voorziet, hangt niet af van de naleving: ook zonder instemming geldt de
Telecommunicatiewet en wijkt de APV. De overtreding is dan er een van art. 5.4. -/
theorem voorziet_zonderInstemming (k : Kabelwerk) (h : art5_4_voorziet k = true)
    (hs : art5_6_spoed k = false) : art5_4_magBeginnen k {} = false := by
  simp [art5_4_magBeginnen, art5_4_procedure, h, hs]

/-- Voor een nutsleiding (gas, water, elektriciteit) voorziet de wet niet; het nutsbedrijf valt
onder APV 2:11 (toelichting APV 2:11). -/
theorem voorziet_geenNutsleiding (k : Kabelwerk) (h : k.voorwerp = .ander) :
    art5_4_voorziet k = false := by
  simp [art5_4_voorziet, art5_2_lid1_gedogen, Kabelwerk.hoofdstuk5, art5_15_kabelHoofdstuk5,
    art1_1_kabel, h]

/-- Glasvezel leggen in een openbare weg: de wet voorziet, met instemming van het college. -/
def voorbeeldGlasvezel : Kabelwerk :=
  { netwerk := { openbareDiensten := true }, voorwerp := .geleidingsdraden, handeling := .aanleg,
    grond := .weg { opLegger := true }, aanbieder := true }

example : art5_4_procedure voorbeeldGlasvezel = some .instemming := by decide

/-- Een bedrijfsnetwerk tussen twee eigen panden is geen openbaar netwerk. -/
example : art5_4_voorziet { voorbeeldGlasvezel with netwerk := {} } = false := by decide

/-- Een weg die feitelijk openstaat maar (nog) geen openbare weg is, is geen openbare grond:
daar geldt de instemmingsregeling niet en blijft APV 2:11 van toepassing. -/
example : art5_4_voorziet
    { voorbeeldGlasvezel with grond := .weg { jarenToegankelijk := 5 } } = false := by decide

end Wetgeving.Telecommunicatiewet
