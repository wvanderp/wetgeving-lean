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
nietigheidsgrond werkt door naar de stem. -/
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
Bij een nieuwe stemming vervallen de eerdere rechtsgevolgen. -/
@[artikel "2:13" 3, artikel "2:13" 4]
def art2_13_oordeelBeslissend (statutenAnders voorstelSchriftelijk nieuweStemming : Bool) : Bool × Bool :=
  let uitslag := !statutenAnders && !nieuweStemming
  (uitslag, uitslag && !voorstelSchriftelijk)

/-- Bij handopsteken kan één stemgerechtigde direct een nieuwe stemming verlangen,
bij schriftelijke stemming is daarvoor de meerderheid vereist. -/
theorem art2_13_herstemming :
    art2_13_oordeelBeslissend false false (art2_13_nieuweStemming true true false false true) = (false, false) ∧
    art2_13_oordeelBeslissend false false (art2_13_nieuweStemming true true false true true) = (true, true) ∧
    art2_13_oordeelBeslissend false true (art2_13_nieuweStemming true false true false true) = (true, false) := by decide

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
totstandkomingsgebreken maken het vernietigbaar. Een afwijkend wettelijk gevolg kan voorgaan. -/
@[artikel "2:14" 1, artikel "2:14" 2, artikel "2:15" 1, artikel "2:15" 2]
def Besluitgebreken.geldigheid (b : Besluitgebreken) (afwijkendWettelijkGevolg : Option Geldigheid := none) : Geldigheid :=
  if b.materieleStrijdMetWetOfStatuten || b.voorafgaandeHandelingOfMededelingOntbreekt then
    afwijkendWettelijkGevolg.getD .nietig
  else if b.totstandkomingsgebrek || !art2_8_gedragNageleefd true b.gedragRedelijkEnBillijk ||
      b.strijdMetReglement then
    .vernietigbaar
  else .geldig

/-- Art. 2:14 lid 2 en 3: de ander kan het ontbreken van de vereiste voorafgaande
handeling of mededeling bekrachtigen met inachtneming van dezelfde vereisten.
Na het verstrijken van een door het orgaan of de wederpartij gestelde redelijke
termijn vervalt de mogelijkheid. -/
@[artikel "2:14" 2, artikel "2:14" 3]
def Besluitgebreken.naBekrachtiging (b : Besluitgebreken) (doorDeAnder zelfdeVereistenInAcht : Bool)
    (laatsteDag : Option Dag) (dag : Dag) : Geldigheid :=
  if doorDeAnder && zelfdeVereistenInAcht && laatsteDag.all (dag ≤ ·) then
    { b with voorafgaandeHandelingOfMededelingOntbreekt := false }.geldigheid
  else b.geldigheid

/-- Bekrachtiging door de juiste persoon herstelt het ontbreken van de eerdere
handeling op de laatste dag. Wie te laat is, of wie ook de wet inhoudelijk schond,
kan met deze bekrachtiging de nietigheid niet opheffen. -/
theorem art2_14_bekrachtiging (d : Dag) :
    let b : Besluitgebreken := { voorafgaandeHandelingOfMededelingOntbreekt := true }
    b.naBekrachtiging true true (some d) d = .geldig ∧
    b.naBekrachtiging true true (some d) (d + 1) = .nietig ∧
    b.naBekrachtiging false true none d = .nietig ∧
    ({ b with materieleStrijdMetWetOfStatuten := true } : Besluitgebreken).naBekrachtiging true true none d = .nietig := by
  simp [Besluitgebreken.naBekrachtiging, Besluitgebreken.geldigheid, art2_8_gedragNageleefd]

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
latere besluit aan dezelfde vereisten voldoet. Tijdens een eerder ingesteld geding
werkt de bevestiging niet. Bij toewijzing neemt het latere besluit het vernietigde
besluit opnieuw, tenzij de strekking van het latere besluit anders is. -/
@[artikel "2:15" 6]
def Besluitgebreken.bevestiging (b : Besluitgebreken) (zelfdeVereisten gedingAanhangig
    vernietigingToegewezen strekkingAnders : Bool) : Bool × Bool :=
  let mogelijk := b.geldigheid == .vernietigbaar && b.totstandkomingsgebrek && zelfdeVereisten
  (mogelijk && !gedingAanhangig && !vernietigingToegewezen,
    mogelijk && vernietigingToegewezen && !strekkingAnders)

/-- Een totstandkomingsgebrek kan worden bevestigd. Een besluit dat uitsluitend in
strijd is met een reglement kan langs deze weg niet worden bevestigd. -/
theorem art2_15_bevestiging :
    let b : Besluitgebreken := { totstandkomingsgebrek := true }
    b.bevestiging true false false false = (true, false) ∧
    b.bevestiging true true false false = (false, false) ∧
    b.bevestiging true false true false = (false, true) ∧
    (Besluitgebreken.mk false false false true true).bevestiging true false false false = (false, false) := by decide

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
Herroeping staat open voor ieder lid of aandeelhouder. -/
@[artikel "2:16" 1]
def art2_16_binding (onherroepelijk rechtspersoonWasPartij herroepen derdenverzetGeslaagd
    lidOfAandeelhouder : Bool) : Bool × Bool :=
  (onherroepelijk && rechtspersoonWasPartij && !herroepen && !derdenverzetGeslaagd, lidOfAandeelhouder)

/-- Art. 2:16 lid 2: goede trouw beschermt de wederpartij bij een tot haar gerichte
rechtshandeling of een besluit dat daarvoor een geldigheidsvereiste is. Bij een
benoeming van een bestuurder of commissaris kan het gebrek ook aan een onkundige
benoemde worden tegengeworpen, met recht op schadevergoeding. -/
@[artikel "2:16" 2]
def art2_16_wederpartij (besluitOngeldig gerichtOfVereist benoemingBestuurderOfCommissaris
    kendeOfBehoordeTeKennen : Bool) : Bool × Bool :=
  (besluitOngeldig && (benoemingBestuurderOfCommissaris || !gerichtOfVereist || kendeOfBehoordeTeKennen),
    besluitOngeldig && benoemingBestuurderOfCommissaris && !kendeOfBehoordeTeKennen)

/-- Een onkundige benoemde kan de ongeldige benoeming niet in stand houden en kan
zijn schade wel verhalen. Een gewone wederpartij krijgt bescherming tegen tegenwerping. -/
theorem art2_16_benoeming :
    art2_16_wederpartij true true true false = (true, true) ∧
    art2_16_wederpartij true true true true = (true, false) ∧
    art2_16_wederpartij true true false false = (false, false) ∧
    art2_16_binding true false false false true = (false, true) ∧
    art2_16_binding true true false false true = (true, true) := by decide

end Wetgeving.BurgerlijkWetboek
