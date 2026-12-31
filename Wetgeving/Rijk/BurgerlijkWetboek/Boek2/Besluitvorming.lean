import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Verwantschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.AlgemeneBepalingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verjaring

/-!
# Burgerlijk Wetboek Boek 2: stemmen en besluiten

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 2:12: ten opzichte van iemand die een recht of kwijtschelding buiten zijn
hoedanigheid als lid, aandeelhouder of lid van een orgaan ontvangt, kunnen ook
de statuten het stemrecht van diens partner en bloedverwanten in rechte lijn uitsluiten. -/
@[artikel "2:12"]
def art2_12_magStemOntzeggen (buitenHoedanigheid rechtOfKwijtschelding zelf echtgenootOfPartner : Bool)
    (bloedverwantschap : Option Verwantschap) : Bool :=
  buitenHoedanigheid && rechtOfKwijtschelding &&
    (zelf || echtgenootOfPartner || bloedverwantschap.any (·.rechteLijn))

/-- Een ouder valt onder de beperking van art. 2:12. Een zus valt er als
bloedverwant in de zijlijn buiten. -/
theorem art2_12_rechteLijn :
    art2_12_magStemOntzeggen true true false false (some ⟨1, 0⟩) = true ∧
    art2_12_magStemOntzeggen true true false false (some ⟨1, 1⟩) = false ∧
    art2_12_magStemOntzeggen false true true false none = false := by decide

/-- Art. 2:13 lid 1: toets de stem als eenzijdige rechtshandeling. Alleen een
nietigheidsgrond werkt door naar de stem. Gekozen lezing: een stem is gericht tot de rechtspersoon,
zodat onbekwaamheid haar vernietigbaar zou maken en dus geldig laat (art. 3:32 lid 2). Andere lezing:
zij is ongericht, en de stem van een onbekwame is dan nietig. -/
@[artikel "2:13" 1]
def art2_13_stemGeldig (gebreken : List Gebrek) : Bool :=
  ({ zijdigheid := .eenzijdigGericht, gebreken := gebreken } : Rechtshandeling).geldigheid != .nietig

/-- Art. 2:13 lid 2: een onbekwaam lid van een vereniging mag zelf stemmen als de
statuten dat toelaten. Buiten die uitzondering stemt zijn wettelijke vertegenwoordiger. -/
@[artikel "2:13" 2]
def art2_13_stemtZelf (onbekwaam verenigingslid statutenVerzettenZich : Bool) : Bool :=
  !onbekwaam || (verenigingslid && !statutenVerzettenZich)

/-- Art. 2:13 lid 3 en 4: na onmiddellijk bezwaar tegen het uitgesproken oordeel
volgt een nieuwe stemming op verlangen van de meerderheid. Zonder hoofdelijke of
schriftelijke stemming volstaat het verlangen van één stemgerechtigde aanwezige. -/
@[artikel "2:13" 3, artikel "2:13" 4]
def art2_13_nieuweStemming (oordeelUitgesproken onmiddellijkBetwist meerderheidVerlangt
    hoofdelijkeOfSchriftelijkeStemming aanwezigeStemgerechtigdeVerlangt : Bool) : Bool :=
  oordeelUitgesproken && onmiddellijkBetwist &&
    (meerderheidVerlangt || (!hoofdelijkeOfSchriftelijkeStemming && aanwezigeStemgerechtigdeVerlangt))

/-- Art. 2:13 lid 3 en 4: het oordeel van de voorzitter beslist over de uitslag en
bij een ongeschreven voorstel ook over de inhoud, tenzij de statuten anders bepalen.
Het gaat om "het in de vergadering … uitgesproken oordeel". Bij een nieuwe stemming vervallen de eerdere rechtsgevolgen. -/
@[artikel "2:13" 3, artikel "2:13" 4]
def art2_13_oordeelBeslissend (inVergaderingUitgesproken statutenAnders voorstelSchriftelijk nieuweStemming : Bool) : Bool × Bool :=
  let uitslag := inVergaderingUitgesproken && !statutenAnders && !nieuweStemming
  (uitslag, uitslag && !voorstelSchriftelijk)

/-- Bij handopsteken kan één stemgerechtigde direct een nieuwe stemming verlangen,
bij schriftelijke stemming is daarvoor de meerderheid vereist. Een uitslag die de voorzitter
later per brief meldt, is niet beslissend. -/
theorem art2_13_herstemming :
    art2_13_oordeelBeslissend true false false (art2_13_nieuweStemming true true false false true) = (false, false) ∧
    art2_13_oordeelBeslissend true false false (art2_13_nieuweStemming true true false true true) = (true, true) ∧
    art2_13_oordeelBeslissend true false true (art2_13_nieuweStemming true false true false true) = (true, false) ∧
    art2_13_oordeelBeslissend false false false false = (false, false) ∧ art2_13_oordeelBeslissend true true false false = (false, false) := by decide

/-- Een enkele onbekwaamheid maakt de stem niet vernietigbaar. Een ontbrekende
wil levert via Boek 3 wel nietigheid op, en een vereniging kan het zelf stemmen
van een onbekwaam lid in haar statuten uitsluiten. -/
theorem art2_13_onbekwaamOfZonderWil :
    art2_13_stemGeldig [.onbekwaamheid] = true ∧ art2_13_stemGeldig [.geenWil] = false ∧
    art2_13_stemtZelf true true false = true ∧ art2_13_stemtZelf true true true = false ∧
    art2_13_stemtZelf true false false = false := by decide

/-- Art. 2:14 en 2:15: onderscheid tussen materiële strijd, een ontbrekende
voorafgaande handeling of mededeling aan een ander, en andere gebreken. -/
@[artikel "2:14" 1, artikel "2:14" 2, artikel "2:15" 1, artikel "2:15" 2]
structure Besluitgebreken where
  materieleStrijdMetWetOfStatuten : Bool := false
  voorafgaandeHandelingOfMededelingOntbreekt : Bool := false
  totstandkomingsgebrek : Bool := false
  gedragRedelijkEnBillijk : Bool := true
  strijdMetReglement : Bool := false

/-- Art. 2:14 lid 1 en 2 en 2:15 lid 1 en 2: ontbreekt de vereiste voorafgaande
handeling van of mededeling aan een ander, dan is het besluit nietig. Andere
totstandkomingsgebreken maken het vernietigbaar. "tenzij uit de wet iets anders voortvloeit" (`afwijkendWettelijkGevolg`)
geldt alleen voor de nietigheid van art. 2:14; een ander gebrek houdt zijn eigen gevolg, en het zwaarste telt. -/
@[artikel "2:14" 1, artikel "2:14" 2, artikel "2:15" 1, artikel "2:15" 2]
def Besluitgebreken.geldigheid (b : Besluitgebreken) (afwijkendWettelijkGevolg : Option Geldigheid := none) : Geldigheid :=
  let uitArt15 : Geldigheid := if b.totstandkomingsgebrek || !art2_8_gedragNageleefd true b.gedragRedelijkEnBillijk ||
      b.strijdMetReglement then .vernietigbaar else .geldig
  if b.materieleStrijdMetWetOfStatuten || b.voorafgaandeHandelingOfMededelingOntbreekt then
    (afwijkendWettelijkGevolg.getD .nietig).zwaarste uitArt15
  else uitArt15

/-- **Dat de wet een besluit van nietigheid redt, redt het niet van een ander gebrek.** Is het ook in strijd met een
reglement, dan blijft het vernietigbaar. -/
theorem art2_14_afwijkendGevolg :
    Besluitgebreken.geldigheid { materieleStrijdMetWetOfStatuten := true } (some .geldig) = .geldig ∧
    Besluitgebreken.geldigheid { materieleStrijdMetWetOfStatuten := true, strijdMetReglement := true } (some .geldig) = .vernietigbaar ∧
    Besluitgebreken.geldigheid { materieleStrijdMetWetOfStatuten := true, strijdMetReglement := true } = .nietig ∧
    Besluitgebreken.geldigheid { strijdMetReglement := true } (some .geldig) = .vernietigbaar := by decide

/-- Wie een termijn voor bekrachtiging stelt (art. 2:14 lid 3). -/
@[artikel "2:14" 3]
inductive Termijnsteller where
  /-- "het orgaan dat het besluit heeft genomen" -/
  | orgaan
  /-- "de wederpartij tot wie het was gericht" -/
  | wederpartij
  | ander
  deriving DecidableEq, Repr

/-- Een termijn die aan de ander is gesteld om te bekrachtigen. -/
@[artikel "2:14" 3]
structure Bekrachtigingstermijn where
  door : Termijnsteller
  /-- "een redelijke termijn" (open norm). -/
  redelijk : Bool
  laatsteDag : Dag
  deriving DecidableEq, Repr

/-- Art. 2:14 lid 3: door deze termijn is bekrachtiging op deze dag "niet meer mogelijk". -/
@[artikel "2:14" 3]
def Bekrachtigingstermijn.verstreken (t : Bekrachtigingstermijn) (dag : Dag) : Bool :=
  t.door != .ander && t.redelijk && decide (t.laatsteDag < dag)

/-- Art. 2:14 lid 2 en 3: de ander kan het ontbreken van de vereiste voorafgaande
handeling of mededeling bekrachtigen met inachtneming van dezelfde vereisten.
Na het verstrijken van een door het orgaan of de wederpartij gestelde redelijke
termijn vervalt de mogelijkheid. -/
@[artikel "2:14" 2, artikel "2:14" 3]
def Besluitgebreken.naBekrachtiging (b : Besluitgebreken) (doorDeAnder zelfdeVereistenInAcht : Bool)
    (termijn : Option Bekrachtigingstermijn) (dag : Dag) (afwijkendWettelijkGevolg : Option Geldigheid := none) : Geldigheid :=
  if doorDeAnder && zelfdeVereistenInAcht && !termijn.any (·.verstreken dag) then
    { b with voorafgaandeHandelingOfMededelingOntbreekt := false }.geldigheid afwijkendWettelijkGevolg
  else b.geldigheid afwijkendWettelijkGevolg

/-- Bekrachtiging door de juiste persoon herstelt het ontbreken van de eerdere
handeling op de laatste dag. Wie te laat is, of wie ook de wet inhoudelijk schond,
kan met deze bekrachtiging de nietigheid niet opheffen. Een onredelijk korte termijn, of een termijn
van een buitenstaander, telt niet. -/
theorem art2_14_bekrachtiging (d : Dag) :
    let b : Besluitgebreken := { voorafgaandeHandelingOfMededelingOntbreekt := true }
    b.naBekrachtiging true true (some ⟨.orgaan, true, d⟩) d = .geldig ∧
    b.naBekrachtiging true true (some ⟨.orgaan, true, d⟩) (d + 1) = .nietig ∧
    b.naBekrachtiging true true (some ⟨.wederpartij, true, d⟩) (d + 1) = .nietig ∧
    b.naBekrachtiging true true (some ⟨.orgaan, false, d⟩) (d + 1) = .geldig ∧
    b.naBekrachtiging true true (some ⟨.ander, true, d⟩) (d + 1) = .geldig ∧
    b.naBekrachtiging false true none d (some .vernietigbaar) = .vernietigbaar ∧
    b.naBekrachtiging false true none d = .nietig ∧
    ({ b with materieleStrijdMetWetOfStatuten := true } : Besluitgebreken).naBekrachtiging true true none d = .nietig := by
  simp [Besluitgebreken.naBekrachtiging, Besluitgebreken.geldigheid, art2_8_gedragNageleefd, Bekrachtigingstermijn.verstreken,
    Geldigheid.zwaarste, Geldigheid.zwaarte]

/-- Art. 2:15 lid 3 en 4: de belanghebbende vordert tegen de rechtspersoon. De
rechtspersoon kan krachtens bestuursbesluit zelf vorderen tegen de aangewezene
en draagt dan de kosten. Vordert een bestuurder in eigen naam, dan moet de
rechtspersoon om aanwijzing van een vervanger voor het bestuur verzoeken. -/
@[artikel "2:15" 3, artikel "2:15" 4]
inductive VernietigingsvorderingBesluit where
  | belanghebbende (redelijkBelang tegenRechtspersoon : Bool)
  | rechtspersoon (krachtensBestuursbesluit tegenAangewezene : Bool)
  | bestuurderEigenNaam (redelijkBelang tegenRechtspersoon : Bool)

/-- Art. 2:15 lid 3–5: de bevoegde rechtbank is die van de woonplaats van de
rechtspersoon. De jaartermijn begint na de eerste van voldoende bekendmaking,
kennisname en kennisgeving. De uitkomst geeft toegang, kostendragerschap volgens
lid 3 onder b en de plicht om een vervanger aan te vragen volgens lid 4. -/
@[artikel "2:15" 3, artikel "2:15" 4, artikel "2:15" 5]
def VernietigingsvorderingBesluit.uitslag (v : VernietigingsvorderingBesluit) (b : Besluitgebreken)
    (rechtbankWoonplaats : Bool) (bekendgemaakt kennisgenomen verwittigd : Option Dag) (ingesteld : Dag) :
    Bool × Bool × Bool :=
  let opTijd := (eerste bekendgemaakt (eerste kennisgenomen verwittigd)).all
    fun begin_ => decide (ingesteld ≤ Kalender.jarenLater begin_ 1)
  let kan := b.geldigheid == .vernietigbaar && rechtbankWoonplaats && opTijd
  match v with
  | .belanghebbende belang tegen => (kan && belang && tegen, false, false)
  | .rechtspersoon bestuursbesluit aangewezene => (kan && bestuursbesluit && aangewezene, true, false)
  | .bestuurderEigenNaam belang tegen => (kan && belang && tegen, false, true)

/-- Art. 2:15 lid 6: bevestiging is mogelijk bij een totstandkomingsgebrek als het
latere besluit aan dezelfde vereisten voldoet. De bevestiging werkt niet "zolang een tevoren ingestelde
vordering tot vernietiging aanhangig is"; een vordering van na de bevestiging houdt haar niet tegen. Bij toewijzing van die tevoren ingestelde vordering neemt het latere besluit het vernietigde
besluit opnieuw, tenzij de strekking van het latere besluit anders is. Uitkomst: (de bevestiging werkt,
het besluit geldt als opnieuw genomen). -/
@[artikel "2:15" 6]
def Besluitgebreken.bevestiging (b : Besluitgebreken) (zelfdeVereisten : Bool) (vorderingIngesteld : Option Dag)
    (bevestigd : Dag) (nogAanhangig vernietigingToegewezen strekkingAnders : Bool) : Bool × Bool :=
  let mogelijk := b.geldigheid == .vernietigbaar && b.totstandkomingsgebrek && zelfdeVereisten
  let tevoren := vorderingIngesteld.any fun d => decide (d < bevestigd)
  (mogelijk && !(tevoren && (nogAanhangig || vernietigingToegewezen)),
    mogelijk && tevoren && vernietigingToegewezen && !strekkingAnders)

/-- Art. 2:15 lid 6: de geldigheid na een bevestiging. Alleen de grond van lid 1 onder a valt weg; strijd met de
redelijkheid en billijkheid (b) of met een reglement (c) blijft een grond voor vernietiging. -/
@[artikel "2:15" 6]
def Besluitgebreken.naBevestiging (b : Besluitgebreken) (bevestigingWerkt : Bool) : Geldigheid :=
  if bevestigingWerkt then { b with totstandkomingsgebrek := false }.geldigheid else b.geldigheid

/-- Een totstandkomingsgebrek kan worden bevestigd. Een besluit dat uitsluitend in
strijd is met een reglement kan langs deze weg niet worden bevestigd, en een besluit met
beide gebreken blijft na de bevestiging vernietigbaar. -/
theorem art2_15_bevestiging (d : Dag) :
    let b : Besluitgebreken := { totstandkomingsgebrek := true }
    let r : Besluitgebreken := { strijdMetReglement := true }
    let beide : Besluitgebreken := { totstandkomingsgebrek := true, strijdMetReglement := true }
    b.bevestiging true none d false false false = (true, false) ∧
    b.bevestiging true (some d) (d + 1) true false false = (false, false) ∧
    b.bevestiging true (some d) (d + 1) false false false = (true, false) ∧
    b.bevestiging true (some (d + 1)) d true false false = (true, false) ∧
    b.bevestiging true (some d) (d + 1) false true false = (false, true) ∧
    b.bevestiging true (some d) (d + 1) false true true = (false, false) ∧
    b.bevestiging true (some (d + 1)) d false true false = (true, false) ∧
    r.bevestiging true none d false false false = (false, false) ∧
    b.naBevestiging (b.bevestiging true none d false false false).1 = .geldig ∧
    b.naBevestiging (b.bevestiging true (some d) (d + 1) true false false).1 = .vernietigbaar ∧
    beide.naBevestiging (beide.bevestiging true none d false false false).1 = .vernietigbaar := by
  simp [Besluitgebreken.bevestiging, Besluitgebreken.naBevestiging, Besluitgebreken.geldigheid, art2_8_gedragNageleefd]

/-- Een belanghebbende kan nog op de verjaardag van de kennisname vernietiging
vorderen. Verwittiging na kennisname verlengt die termijn niet. -/
theorem art2_15_jaar (d : Dag) :
    let v := VernietigingsvorderingBesluit.belanghebbende true true
    let b : Besluitgebreken := { totstandkomingsgebrek := true }
    (v.uitslag b true none (some d) (some (d + 1)) (Kalender.jarenLater d 1)).1 = true ∧
    (v.uitslag b true none (some d) (some (d + 1)) (Kalender.jarenLater d 1 + 1)).1 = false := by
  simp [VernietigingsvorderingBesluit.uitslag,
    Besluitgebreken.geldigheid, eerste, Nat.min_eq_left (Nat.le_succ d)]

/-- Art. 2:16 lid 1: de onherroepelijke uitspraak over de nietigheid of vernietiging
bindt eenieder als de rechtspersoon partij was, behoudens herroeping en derdenverzet.
Herroeping van zo'n bindende uitspraak staat open voor ieder lid of iedere aandeelhouder, ook als hij geen partij was. -/
@[artikel "2:16" 1]
def art2_16_binding (onherroepelijk rechtspersoonWasPartij herroepen derdenverzetGeslaagd
    lidOfAandeelhouder : Bool) : Bool × Bool :=
  let bindend := onherroepelijk && rechtspersoonWasPartij && !herroepen && !derdenverzetGeslaagd
  (bindend, bindend && lidOfAandeelhouder)

/-- Art. 2:16 lid 2: goede trouw beschermt de wederpartij bij een tot haar gerichte
rechtshandeling of een besluit dat daarvoor een geldigheidsvereiste is. Bij een
benoeming van een bestuurder of commissaris kan het gebrek ook "aan de benoemde" worden
tegengeworpen als hij onkundig was, met recht op schadevergoeding. Een ander die op de benoeming
afging, houdt zijn bescherming. Uitkomst: (tegenwerpelijk, recht op schadevergoeding). -/
@[artikel "2:16" 2]
def art2_16_wederpartij (besluitOngeldig gerichtOfVereist benoemingBestuurderOfCommissaris
    wederpartijIsBenoemde kendeOfBehoordeTeKennen : Bool) : Bool × Bool :=
  let benoemde := benoemingBestuurderOfCommissaris && wederpartijIsBenoemde
  (besluitOngeldig && (benoemde || !gerichtOfVereist || kendeOfBehoordeTeKennen),
    besluitOngeldig && benoemde && !kendeOfBehoordeTeKennen)

/-- Een onkundige benoemde kan de ongeldige benoeming niet in stand houden en kan
zijn schade wel verhalen. Een gewone wederpartij krijgt bescherming tegen tegenwerping, ook een bv die een
managementovereenkomst sloot die op de benoeming steunt. Tegen een uitspraak zonder de
rechtspersoon als partij heeft een lid geen herroeping nodig: zij bindt hem niet. -/
theorem art2_16_benoeming :
    art2_16_wederpartij true true true true false = (true, true) ∧
    art2_16_wederpartij true true true true true = (true, false) ∧
    art2_16_wederpartij true true true false false = (false, false) ∧
    art2_16_wederpartij true true true false true = (true, false) ∧
    art2_16_wederpartij true true false true false = (false, false) ∧
    art2_16_binding true false false false true = (false, false) ∧
    art2_16_binding false true false false true = (false, false) ∧
    art2_16_binding true true false false true = (true, true) := by decide

/-- **De statuten kunnen het stemrecht ontzeggen aan het lid zelf, aan diens partner en aan diens kinderen, elk apart.** Aan een vreemde niet. -/
theorem art2_12_elkApart : art2_12_magStemOntzeggen true true true false none = true ∧ art2_12_magStemOntzeggen true true false true none = true ∧
    art2_12_magStemOntzeggen true true false false (some ⟨0, 1⟩) = true ∧ art2_12_magStemOntzeggen true true false false none = false := by decide

/-- **Alleen onredelijk gedrag is al genoeg om een besluit te laten vernietigen** (art. 2:15 lid 1 onder b). Is er geen termijn gesteld, dan kan de ander nog
steeds bekrachtigen. -/
theorem art2_15_onredelijk (d : Dag) : ({ gedragRedelijkEnBillijk := false } : Besluitgebreken).geldigheid = .vernietigbaar ∧
    ({ voorafgaandeHandelingOfMededelingOntbreekt := true } : Besluitgebreken).naBekrachtiging true true none d = .geldig := by
  simp [Besluitgebreken.naBekrachtiging, Besluitgebreken.geldigheid, art2_8_gedragNageleefd]

/-- **Wie een besluit wil laten vernietigen, moet aan alle eisen van art. 2:15 lid 3 voldoen.** Vordert de rechtspersoon zelf, dan met een bestuursbesluit, tegen
een aangewezene en op eigen kosten; vordert een bestuurder in eigen naam, dan moet er een vervanger voor het bestuur komen. Is het besluit nog nergens bekend,
dan loopt er geen termijn. -/
theorem art2_15_wieVordert : let d := Datum.nr ⟨2026, 9, 1⟩; let b : Besluitgebreken := { totstandkomingsgebrek := true }
    let u (v : VernietigingsvorderingBesluit) := v.uitslag b true none (some d) none d
    u (.belanghebbende true true) = (true, false, false) ∧ u (.belanghebbende false true) = (false, false, false) ∧ u (.belanghebbende true false) = (false, false, false) ∧
    u (.rechtspersoon true true) = (true, true, false) ∧ u (.rechtspersoon false true) = (false, true, false) ∧ u (.rechtspersoon true false) = (false, true, false) ∧
    u (.bestuurderEigenNaam true true) = (true, false, true) ∧ u (.bestuurderEigenNaam false true) = (false, false, true) ∧
    u (.bestuurderEigenNaam true false) = (false, false, true) ∧
    (VernietigingsvorderingBesluit.rechtspersoon true true).uitslag b false none (some d) none d = (false, true, false) ∧
    (VernietigingsvorderingBesluit.bestuurderEigenNaam true true).uitslag b false none (some d) none d = (false, false, true) ∧
    (VernietigingsvorderingBesluit.belanghebbende true true).uitslag b true none none none d = (true, false, false) := by decide +kernel

/-- **Een vordering van de dag van de bevestiging zelf is niet "tevoren" ingesteld**, en zonder vordering is er niets om opnieuw te nemen. -/
theorem art2_15_nietTevoren (d : Dag) : let b : Besluitgebreken := { totstandkomingsgebrek := true }
    b.bevestiging true (some d) d true false false = (true, false) ∧ b.bevestiging true none d false true false = (true, false) ∧
    b.bevestiging true (some d) (d + 1) true false false = (false, false) := by
  simp [Besluitgebreken.bevestiging, Besluitgebreken.geldigheid, art2_8_gedragNageleefd]

end Wetgeving.BurgerlijkWetboek
