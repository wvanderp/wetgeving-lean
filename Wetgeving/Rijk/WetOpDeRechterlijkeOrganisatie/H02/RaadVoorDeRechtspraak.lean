import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Bestuur
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Onafhankelijkheid

/-!
# Wet op de rechterlijke organisatie, afdeling 6 (art. 84–96, 105 en 107–108): de Raad voor de rechtspraak

Bron: BWBR0001830, toestand 2023-07-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0001830/2024-02-09>
-/

namespace Wetgeving.WetOpDeRechterlijkeOrganisatie

/-! ## Samenstelling (art. 84 en 85) -/

/-- De samenstelling van de Raad. Rechterlijke leden zijn rechters, of rechters van de Centrale Raad van Beroep of het College van Beroep voor het
bedrijfsleven, met een aanstelling. -/
@[artikel "84" 1, artikel "84" 2, artikel "84" 4, artikel "84" 5]
structure Raadssamenstelling where
  rechterlijk : Nat
  nietRechterlijk : Nat
  voorzitterRechterlijk : Bool
  deriving DecidableEq, Repr

/-- Art. 84 lid 2, 4 en 5: drie tot vijf leden; bij drie of vier twee rechterlijke, bij vijf drie; de voorzitter is rechterlijk lid. -/
@[artikel "84" 2, artikel "84" 4, artikel "84" 5]
def Raadssamenstelling.geldig (r : Raadssamenstelling) : Bool :=
  let n := r.rechterlijk + r.nietRechterlijk
  decide (3 ≤ n) && decide (n ≤ 5) && r.rechterlijk == (if n = 5 then 3 else 2) && r.voorzitterRechterlijk

/-- **Bij vier leden hebben de rechters geen meerderheid.** Wel geeft de voorzitter, een rechter, bij staking de doorslag. -/
theorem raad_rechtersMeerderheid (r : Raadssamenstelling) (h : r.geldig = true) :
    r.nietRechterlijk < r.rechterlijk ∨ (r.rechterlijk = 2 ∧ r.nietRechterlijk = 2) := by
  simp only [Raadssamenstelling.geldig, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  split at h <;> omega

/-- Art. 84 lid 4 en 6: wat een lid van de Raad niet tevens mag zijn. `rechterlijkLid`: hij is een van de rechterlijke leden. -/
@[artikel "84" 4, artikel "84" 6]
def raadOnverenigbaar (rechterlijkLid : Bool) : Betrekking → Bool
  | .advocaatOfNotaris | .lidRaadVoorDeRechtspraak => false
  | .rechterlijk a => a.onderdeel == 1 || (decide (4 ≤ a.onderdeel) && decide (a.onderdeel ≤ 9)) || (!rechterlijkLid && a.metRechtspraakBelast)
  | _ => true

/-- **De Raad en het gerechtsbestuur kennen niet dezelfde verboden.** Een niet-rechterlijk lid van de Raad mag volgens deze wet advocaat zijn, een
niet-rechterlijk bestuurslid van een gerecht niet. Ook wie in opleiding is tot rechter of officier (onderdeel 10°) kan wel in de Raad, maar niet in een
gerechtsbestuur. Voor rechters volgt het verbod om advocaat te zijn uit art. 44 Wet rechtspositie rechterlijke ambtenaren. -/
theorem raad_advocaat : raadOnverenigbaar false .advocaatOfNotaris = false ∧ Bestuursrol.nietRechterlijkLid.onverenigbaar .advocaatOfNotaris = true ∧
    raadOnverenigbaar false (.rechterlijk .officierInOpleiding) = false ∧
    Bestuursrol.nietRechterlijkLid.onverenigbaar (.rechterlijk .officierInOpleiding) = true := by decide

/-- De commissie van aanbeveling (art. 85 lid 2). -/
@[artikel "85" 2]
inductive Aanbevelingslid where
  /-- De president van een gerecht, tevens voorzitter. -/
  | president
  | verenigingVoorRechtspraak | collegeVanAfgevaardigden | nietRechterlijkBestuurslid | aangewezenDoorMinister
  deriving DecidableEq, Repr

/-- Art. 85 lid 2: de voorzitter. -/
@[artikel "85" 2]
def Aanbevelingslid.voorzitter (l : Aanbevelingslid) : Bool := l == .president

/-- Een aanbeveling voor een vacature in de Raad (art. 85). -/
@[artikel "85" 1, artikel "85" 3]
structure Raadsaanbeveling where
  opLijst : Nat
  /-- De lijst is vastgesteld in overeenstemming met de Raad. -/
  overeenstemmingRaad : Bool
  lijstVastgesteld : Dag
  aanbevolen : Nat
  gezonden : Dag
  deriving DecidableEq, Repr

/-- Art. 85 lid 1 en 3: hooguit zes namen op de lijst, daaruit hooguit drie, binnen acht weken. -/
@[artikel "85" 1, artikel "85" 3]
def Raadsaanbeveling.inOrde (a : Raadsaanbeveling) : Bool :=
  a.overeenstemmingRaad && decide (a.opLijst ≤ 6) && decide (a.aanbevolen ≤ 3) && decide (a.aanbevolen ≤ a.opLijst) &&
    decide (a.gezonden ≤ a.lijstVastgesteld + weken 8)

/-- Art. 86 lid 2–5: moet ontslag als lid van de Raad volgen? De regels zijn die van het gerechtsbestuur, met één extra: een niet-rechterlijk lid dat rechter
wordt, verliest zijn plaats. -/
@[artikel "86" 2, artikel "86" 3, artikel "86" 4, artikel "86" 5]
def raadslidOntslag (rechterlijkLid : Bool) (g : Bestuursontslaggrond) : Option Bool :=
  (if rechterlijkLid then Bestuursrol.anderRechterlijkLid else .nietRechterlijkLid).ontslag g

example : raadslidOntslag false .benoemdTotRechter = some true ∧ raadslidOntslag true (.ontslagenAlsRechter true) = none := by decide

/-- Art. 86 lid 1: tijdens de benoeming krijgt een rechterlijk lid alleen het salaris van zijn functie in de Raad. Anders dan bij het gerechtsbestuur
(art. 16 lid 1) is er geen toelage na afloop. -/
@[artikel "86" 1]
def art86_salaris (benoemd : Bool) (raadssalaris rechterssalaris : Nat) : Nat := if benoemd then raadssalaris else rechterssalaris

/-! ## Beslissen (art. 87) -/

/-- Art. 87 lid 1: hoeveel leden er moeten zijn: twee van de drie, drie van de vier of vijf. -/
@[artikel "87" 1]
def raadsquorum (leden : Nat) : Nat := if leden ≤ 3 then 2 else 3

/-- Art. 87 lid 1–3: de beslissing van de Raad; `none`: er is er geen. -/
@[artikel "87" 1, artikel "87" 2, artikel "87" 3]
def raadsbeslissing (leden : Nat) (s : Stemming) : Option Bool := if raadsquorum leden ≤ s.aanwezig then s.uitslag else none

/-- **Twee van de vijf leden kunnen een beslissing dragen.** Drie zijn genoeg voor het quorum, en daarvan is twee een meerderheid. -/
example : raadsbeslissing 5 ⟨2, 1, some false⟩ = some true ∧ raadsbeslissing 5 ⟨2, 0, some true⟩ = none := by decide

/-- Art. 95 lid 2: voor adviezen geldt hoofdstuk 4 van de Kaderwet adviescolleges, dus ook art. 20 lid 2: ten minste de helft van de leden. -/
@[artikel "95" 2]
def adviesquorum (leden : Nat) : Nat := (leden + 1) / 2

vereist KaderwetAdviescolleges art "20" lid 2 voor adviesquorum omdat "de helft van de leden"
vereist KaderwetAdviescolleges art "24" voor adviesquorum omdat "het standpunt van de minister binnen drie maanden"

/-- **Bij vier leden botsen de twee regels**: voor een beslissing zijn er drie nodig, voor een advies volgens de Kaderwet twee. Bij drie en vijf leden komen
ze overeen. -/
theorem quorum_advies (n : Nat) (h : 3 ≤ n) (h' : n ≤ 5) : adviesquorum n = raadsquorum n ↔ n ≠ 4 := by
  have : n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases this with rfl | rfl | rfl <;> decide

/-- Art. 87 lid 4: het reglement van de Raad gaat naar de minister en in de Staatscourant. Goedkeuring is niet nodig, anders dan bij het College van
procureurs-generaal (art. 131 lid 4). -/
@[artikel "87" 4]
def art87_reglementInOrde (gezondenAanMinister inStaatscourant : Bool) : Bool := gezondenAanMinister && inStaatscourant

/-! ## Taken en aanwijzingen (art. 89–95 en 105) -/

/-- De taken van de Raad (art. 91, 94 en 95). -/
@[artikel "91" 1, artikel "94", artikel "95" 1]
inductive Raadstaak where
  | begrotingVoorbereiden             -- art. 91 lid 1 onder a
  | budgettenToekennen                -- b
  | bedrijfsvoeringOndersteunen       -- c
  | toezichtBegroting                 -- d
  | toezichtBedrijfsvoering           -- e
  | wervingEnOpleiding                -- f
  /-- Art. 94: steun aan uniforme rechtstoepassing en juridische kwaliteit. -/
  | uniformeRechtstoepassing
  /-- Art. 95: advies aan regering en Staten-Generaal over de rechtspleging, na overleg met de gerechten. -/
  | adviseren
  deriving DecidableEq, Repr

/-- De taak staat in art. 91. -/
@[artikel "91" 1]
def Raadstaak.inArt91 : Raadstaak → Bool
  | .uniformeRechtstoepassing | .adviseren => false
  | _ => true

/-- Art. 91 lid 2: bij welke taken de vijf aandachtspunten horen. -/
@[artikel "91" 2]
def Raadstaak.bijzondereZorg (t : Raadstaak) : Bool := t == .bedrijfsvoeringOndersteunen || t == .toezichtBedrijfsvoering

/-- Als welke handeling een taak voor de onafhankelijkheid telt (art. 96). -/
@[artikel "96" 1, artikel "96" 2]
def Raadstaak.handeling (t : Raadstaak) : Bestuurshandeling := if t.inArt91 then .raadOverig else .raadKwaliteitOfAdvies

/-- Een algemene aanwijzing van de Raad aan gerechtsbesturen (art. 92) of van de minister aan de Raad (art. 93). -/
@[artikel "92" 1, artikel "92" 2, artikel "92" 3, artikel "93" 1, artikel "93" 2, artikel "93" 3, artikel "93" 5]
structure AlgemeneAanwijzing where
  taak : Raadstaak
  /-- Noodzakelijk voor een goede bedrijfsvoering. -/
  noodzakelijk : Bool
  /-- Het College van afgevaardigden (art. 92) of de Raad (art. 93) kon zijn zienswijze geven. -/
  zienswijzeGevraagd : Bool
  /-- Art. 92 lid 2: de motivering gaat in op de zienswijze. Art. 93 lid 3: voornemen en motivering zijn schriftelijk meegedeeld. -/
  motivering : Bool
  inStaatscourant : Bool
  /-- Raakt de aanwijzing zaken? -/
  bemoeienis : Bemoeienis
  deriving DecidableEq, Repr

/-- De eisen die art. 92 en 93 gemeen hebben. -/
@[artikel "92" 1, artikel "92" 2, artikel "92" 3, artikel "93" 1, artikel "93" 2, artikel "93" 3, artikel "93" 5]
def AlgemeneAanwijzing.vormInOrde (a : AlgemeneAanwijzing) : Bool :=
  a.taak.inArt91 && a.noodzakelijk && a.zienswijzeGevraagd && a.motivering && a.inStaatscourant

/-- Art. 92: mag de Raad de aanwijzing geven? -/
@[artikel "92" 1, artikel "92" 2, artikel "92" 3, artikel "96" 2]
def AlgemeneAanwijzing.doorRaad (a : AlgemeneAanwijzing) : Bool := a.vormInOrde && a.taak.handeling.toegestaan a.bemoeienis

/-- Art. 93: mag de minister de aanwijzing geven? `raadZietStrijd`: de zienswijze van de Raad luidt dat zij met art. 109 in strijd zal zijn. -/
@[artikel "93" 1, artikel "93" 2, artikel "93" 3, artikel "93" 4, artikel "93" 5, artikel "109"]
def AlgemeneAanwijzing.doorMinister (a : AlgemeneAanwijzing) (raadZietStrijd : Bool) : Bool :=
  a.vormInOrde && !raadZietStrijd && Bestuurshandeling.minister.toegestaan a.bemoeienis

/-- **De Raad kan een aanwijzing van de minister tegenhouden.** Zegt hij dat zij de rechtspraak raakt, dan komt zij er niet, ook als dat onjuist is. -/
theorem raad_blokkeert (a : AlgemeneAanwijzing) : a.doorMinister true = false := by simp [AlgemeneAanwijzing.doorMinister]

/-- De minister kan de Raad dus nooit voorschrijven hoe die adviseert of juridische kwaliteit bevordert. -/
theorem aanwijzing_nietOverAdvies (a : AlgemeneAanwijzing) (h : a.taak = .adviseren) (b : Bool) : a.doorMinister b = false := by
  simp [AlgemeneAanwijzing.doorMinister, AlgemeneAanwijzing.vormInOrde, h, Raadstaak.inArt91]

/-- Wie aan wie desgevraagd inlichtingen geeft. -/
@[artikel "36" 1, artikel "90" 4, artikel "105"]
inductive Inlichtingenplicht where
  | bestuurAanRaad | raadAanCollegeVanAfgevaardigden | raadAanMinister
  deriving DecidableEq, Repr

/-- Art. 36, 90 lid 4 en 105: de inlichtingen die de ontvanger voor zijn taak nodig heeft. -/
@[artikel "36" 1, artikel "90" 4, artikel "105"]
def Inlichtingenplicht.geldt (_ : Inlichtingenplicht) (gevraagd nodigVoorTaak : Bool) : Bool := gevraagd && nodigVoorTaak

/-- Art. 36 lid 2: over het verstrekken kan de Raad algemene aanwijzingen geven, maar alleen voor de bedrijfsvoering. -/
@[artikel "36" 2]
def art36_lid2_aanwijzing (t : Bestuurstaak) : Bool := t.aanwijzingMogelijk

/-- Art. 90 lid 1–3: in het College van afgevaardigden zitten de gerechten en twee colleges; het adviseert de Raad, gevraagd of niet. -/
@[artikel "90" 1, artikel "90" 2, artikel "90" 3]
inductive Afvaardiging where
  /-- De Hoge Raad is geen gerecht in de zin van afdeling 6 (art. 3). -/
  | gerecht (g : Gerecht)
  | centraleRaadVanBeroep | collegeVanBeroepBedrijfsleven
  deriving DecidableEq, Repr

/-- Wie een vertegenwoordiger stuurt. -/
@[artikel "3", artikel "90" 2]
def Afvaardiging.stuurtVertegenwoordiger : Afvaardiging → Bool
  | .gerecht g => g != .hogeRaad
  | _ => true

/-- Art. 89 lid 1: het bureau ondersteunt de Raad. -/
@[artikel "89" 1]
def art89_bureau : Functionaris := .gerechtsambtenaar

/-! ## Ingrijpen (art. 38, 39, 107 en 108) -/

/-- Tegen wie wordt opgetreden. -/
@[artikel "38" 1, artikel "107" 1]
inductive Bestuurscollege where
  /-- Art. 38: op voorstel van de Raad, voordracht van de minister. -/
  | gerechtsbestuur
  /-- Art. 107: op voordracht van de minister. -/
  | raadVoorDeRechtspraak
  deriving DecidableEq, Repr

/-- Wat er over een lid vaststaat. -/
@[artikel "38" 1, artikel "107" 1]
inductive Ongeschiktheid where
  | geen
  /-- Een ernstig vermoeden. -/
  | vermoeden
  | vastgesteld
  /-- Ongeschikt door ziekte: daarvoor geldt deze regeling niet. -/
  | doorZiekte
  deriving DecidableEq, Repr

/-- Een ontslag of schorsing als lid. -/
@[artikel "38" 1, artikel "38" 2, artikel "107" 1, artikel "107" 2]
structure Bestuursingreep where
  college : Bestuurscollege
  /-- `true`: ontslag; `false`: schorsing. -/
  ontslag : Bool
  feiten : Ongeschiktheid
  voorstelRaad : Bool
  voordrachtMinister : Bool
  koninklijkBesluit : Bool
  deriving DecidableEq, Repr

/-- Art. 38 lid 1 en 2 en 107 lid 1 en 2: is de ingreep toegestaan? Voor ontslag is een vermoeden niet genoeg. -/
@[artikel "38" 1, artikel "38" 2, artikel "107" 1, artikel "107" 2]
def Bestuursingreep.toegestaan (i : Bestuursingreep) : Bool :=
  i.koninklijkBesluit && i.voordrachtMinister && (i.college == .raadVoorDeRechtspraak || i.voorstelRaad) &&
    (i.feiten == .vastgesteld || (i.feiten == .vermoeden && !i.ontslag))

/-- **De minister kan een gerechtsbestuur niet op eigen initiatief wegsturen**: zonder voorstel van de Raad kan het niet. De Raad zelf wel. -/
theorem ingreep_voorstelRaad (i : Bestuursingreep) (h : i.toegestaan = true) (hr : i.voorstelRaad = false) :
    i.college = .raadVoorDeRechtspraak := by
  rcases i with ⟨c, o, f, v, m, k⟩
  simp only at hr
  subst hr
  cases c
  · simp [Bestuursingreep.toegestaan] at h
  · rfl

/-- Art. 38 lid 3 en 107 lid 3: bewindvoerders komen er alleen als alle leden weg zijn, voor een bepaalde termijn. Voor hen gelden dezelfde
onverenigbaarheden. -/
@[artikel "38" 3, artikel "107" 3]
def bewindvoerderAanstellen (ledenOver : Nat) (termijnBepaald : Bool) (betrekkingen : List Betrekking) : Bestuurscollege → Bool
  | .gerechtsbestuur => ledenOver == 0 && termijnBepaald && !betrekkingen.any Bestuursrol.nietRechterlijkLid.onverenigbaar
  | .raadVoorDeRechtspraak => ledenOver == 0 && termijnBepaald && !betrekkingen.any (raadOnverenigbaar true)

/-- **Blijft er één bestuurslid over, dan kan niemand beslissen en kan er ook geen bewindvoerder komen**: het quorum is twee, en bewind vergt dat alle leden
weg zijn. -/
theorem bestuur_patstelling (s : Stemming) (h : s.aanwezig ≤ 1) (t : Bool) (l : List Betrekking) :
    bestuursbeslissing 3 s = none ∧ bewindvoerderAanstellen 1 t l .gerechtsbestuur = false := by
  refine ⟨?_, rfl⟩
  have : art17_quorum 3 s.aanwezig = false := by simp only [art17_quorum, decide_eq_false_iff_not]; omega
  simp [bestuursbeslissing, this]

/-- Art. 39 en 108: beroep bij de Hoge Raad, dat twee dingen toetst: kon de Kroon in redelijkheid tot dit oordeel komen, en bleef de minister van zaken af
(art. 109)? -/
@[artikel "39" 1, artikel "39" 2, artikel "108" 1, artikel "108" 2]
def ingreepStandhouden (redelijkOordeel : Bool) (redenMinister : Bemoeienis) : Bool :=
  redelijkOordeel && Bestuurshandeling.minister.toegestaan redenMinister

/-- **Een bestuurder kan niet weg omdat rechters verkeerd oordelen**, ook niet als hij verder ongeschikt is. -/
theorem ingreep_nietOmUitspraken (r : Bool) : ingreepStandhouden r .concreteZaak = false ∧ ingreepStandhouden r .categorieVanZaken = false := by
  cases r <;> decide

/-- Art. 39 lid 3 en 108 lid 3: welke delen van hoofdstuk 8 Awb niet gelden: afdeling 8.1.1 (de bevoegde rechter), art. 8:10, 8:11 en 8:13 (kamers en
verwijzing) en 8:86 (meteen uitspraak in de hoofdzaak). -/
@[artikel "39" 3, artikel "108" 3]
def ingreep_awbGeldt (bepaling : String) : Bool := !["afdeling 8.1.1", "8:10", "8:11", "8:13", "8:86"].contains bepaling

end Wetgeving.WetOpDeRechterlijkeOrganisatie
