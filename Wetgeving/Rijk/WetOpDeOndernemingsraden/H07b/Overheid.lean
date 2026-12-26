import Wetgeving.Rijk.WetOpDeRechterlijkeIndeling.H01.Gerechten
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Onafhankelijkheid
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H04.Overleg
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H07.Bedrijfscommissies

/-!
# Wet op de ondernemingsraden, hoofdstuk VII B (art. 46d en 46e): ondernemingsraden bij de overheid

Bron: BWBR0002747, toestand van 18 februari 2023.
<https://wetten.overheid.nl/BWBR0002747/2023-02-18>

De raad van een gemeente of ministerie praat mee over het werk, niet over de politiek. En een rechtbank kan niet over haar eigen ondernemingsraad oordelen.
-/

namespace Wetgeving.WetOpDeOndernemingsraden

open WetOpDeRechterlijkeIndeling (Rechtbank Gerechtshof)
open WetOpDeRechterlijkeOrganisatie (Bestuurshandeling Bemoeienis)

/-! ## Wanneer geldt dit hoofdstuk? (art. 46d, aanhef) -/

/-- Een onderneming bij de overheid (art. 46d, aanhef). -/
@[artikel "46d"]
structure Overheidsonderneming where
  /-- Er wordt (nagenoeg) uitsluitend krachtens publiekrechtelijke aanstelling gewerkt. -/
  nagenoegAllenAangesteld : Bool
  /-- Zij is overheidswerkgever in de zin van de Ambtenarenwet 2017. -/
  overheidswerkgever : Bool
  deriving DecidableEq, Repr

vereist Ambtenarenwet2017 art "2" voor Overheidsonderneming omdat "art. 46d: wie overheidswerkgever is"

@[artikel "46d"]
def Overheidsonderneming.hoofdstuk7bGeldt (o : Overheidsonderneming) : Bool := o.nagenoegAllenAangesteld || o.overheidswerkgever

/-! ## Wie is geen bestuurder? (art. 46d onder a) -/

/-- De ambtsdragers die niet als bestuurder tellen (art. 46d onder a). -/
@[artikel "46d"]
inductive Ambtsdrager where
  /-- 1°: minister of staatssecretaris. -/
  | bewindspersoon
  /-- 2°: commissaris van de Koning, gedeputeerde of statenlid. -/
  | provinciebestuur
  /-- 3°: burgemeester, wethouder of raadslid. -/
  | gemeentebestuur
  /-- 4°: voorzitter of lid van het dagelijks of algemeen bestuur van een waterschap. -/
  | waterschapsbestuur
  /-- 5°: voorzitter of lid van een Kamer der Staten-Generaal. -/
  | kamerlid
  /-- 6° -/
  | raadVanState
  /-- 7° -/
  | algemeneRekenkamer
  /-- 8°: ombudsman of substituut-ombudsman. -/
  | nationaleOmbudsman
  deriving DecidableEq, Repr

/-- Art. 1 lid 1 onder e met art. 46d onder a: bestuurder in de zin van de wet. -/
@[artikel "46d", artikel "1" 1]
def bestuurderBijOverheid (o : Overheidsonderneming) (z : Zeggenschap) (ambt : Option Ambtsdrager) : Bool :=
  z.bestuurder && !(o.hoofdstuk7bGeldt && ambt.isSome)

/-- **De burgemeester is de hoogste baas, maar niet de bestuurder.** Aan tafel zit dan de gemeentesecretaris: de hoogste zonder politiek ambt. -/
theorem burgemeester_geenBestuurder (o : Overheidsonderneming) (h : o.hoofdstuk7bGeldt = true) (z : Zeggenschap) (a : Ambtsdrager) :
    bestuurderBijOverheid o z (some a) = false ∧ bestuurderBijOverheid o ⟨true, true⟩ none = true := by
  simp [bestuurderBijOverheid, h, Zeggenschap.bestuurder]

/-! ## Waarover niet? (art. 46d onder b en c) -/

/-- Een overheidstaak waarover de raad wil praten (art. 46d onder b en c). -/
@[artikel "46d"]
inductive Overheidsonderwerp where
  /-- b: vaststelling van publiekrechtelijke taken, het beleid daarover of de uitvoering ervan. -/
  | publiekeTaak
  /-- c: bij een gerecht: de taken van art. 23 lid 2 en 3 Wet op de rechterlijke organisatie. -/
  | rechterlijkeTaak (b : Bemoeienis)
  /-- De eigen organisatie, zoals huisvesting. -/
  | organisatie
  deriving DecidableEq, Repr

/-- Art. 46d onder b en c: hoort het bij "de aangelegenheden, de onderneming betreffende"? `gevolgenVoorWerk`: het gaat om de gevolgen voor de werkzaamheden van het
personeel. -/
@[artikel "46d"]
def Overheidsonderwerp.bespreekbaar (gevolgenVoorWerk : Bool) : Overheidsonderwerp → Bool
  | .organisatie => true
  | .publiekeTaak => gevolgenVoorWerk
  | .rechterlijkeTaak b => b == .geenZaken || gevolgenVoorWerk

/-- **De raad van een rechtbank krijgt geen stem die het bestuur zelf niet heeft.** Waar het gerechtsbestuur bij zijn bedrijfsvoering van af moet blijven (art. 23
lid 2 Wet op de rechterlijke organisatie), daar blijft ook het overleg van af; alleen over de gevolgen voor het werk mag het gaan. -/
theorem rechterlijkeTaak_zoalsBestuur (b : Bemoeienis) :
    (Overheidsonderwerp.rechterlijkeTaak b).bespreekbaar false = Bestuurshandeling.bestuurBedrijfsvoering.toegestaan b ∧
    (Overheidsonderwerp.rechterlijkeTaak b).bespreekbaar true = true := by cases b <;> decide

/-- Art. 23 lid 2 sluit bij een gewone ondernemer al het beleid over een publieke taak uit; art. 46d onder b doet dat ook voor de vaststelling van taken. Over de gevolgen
voor het werk mag het in beide gevallen gaan. -/
theorem publiekeTaak_gelijk (g : Bool) : Overheidsonderwerp.publiekeTaak.bespreekbaar g = (Overlegonderwerp.publiekeTaakUitvoering g).bespreekbaar := rfl

/-! ## Wie beslist in plaats van de Raad? (art. 46d onder d, 46e) -/

/-- Art. 46d onder d: de bevoegdheden die bij de overheid naar de minister van Binnenlandse Zaken gaan. -/
@[artikel "46d"]
def RaadBevoegdheid.naarMinisterBZK : RaadBevoegdheid → Bool
  | .ontheffing | .reglementsverordening | .bedrijfscommissieInstellen | .organisatiesAanwijzen | .werkwijzeRegelen | .aanwijzingIntrekken => true
  | .commissieKiezen | .bevorderen => false

/-- Hoeveel instemming de minister nodig heeft van werkgevers en vakcentrales (art. 46e lid 3). -/
@[artikel "46e" 3]
inductive Instemmingseis where
  | tweeDerde | meerderheid
  deriving DecidableEq, Repr

/-- Art. 46e lid 3: de eis per bevoegdheid; `none`: de wet noemt er geen. -/
@[artikel "46e" 3]
def RaadBevoegdheid.instemmingseis : RaadBevoegdheid → Option Instemmingseis
  | .reglementsverordening | .werkwijzeRegelen => some .tweeDerde
  | .ontheffing | .bedrijfscommissieInstellen | .organisatiesAanwijzen | .aanwijzingIntrekken => some .meerderheid
  | .commissieKiezen | .bevorderen => none

/-- **De minister beslist nergens alleen.** Voor elke bevoegdheid die hij van de Raad overneemt, en voor geen andere, heeft hij instemming nodig. De zwaarste eis geldt
voor de regels die de Raad bij verordening stelt. -/
theorem minister_nooitAlleen (b : RaadBevoegdheid) : b.instemmingseis.isSome = b.naarMinisterBZK ∧ (b.instemmingseis = some .tweeDerde ↔ b.bijVerordening = true) := by
  cases b <;> decide

/-- **Welke commissie bevoegd is, kiest bij de overheid nog steeds de Raad.** Art. 46d onder d neemt art. 37 over, maar niet art. 46, dat ook over het instellen van een
aparte commissie gaat. -/
theorem commissieKiezen_blijftBijRaad : RaadBevoegdheid.commissieKiezen.naarMinisterBZK = false ∧ RaadBevoegdheid.bedrijfscommissieInstellen.naarMinisterBZK = true := by decide

/-- De stemmen in het overleg met de minister (art. 46e lid 1 en 2). -/
@[artikel "46e" 1, artikel "46e" 2]
structure Sectoroverleg where
  /-- Lid 2: beide kanten hebben evenveel stemmen. -/
  stemmenPerKant : Nat
  voorWerkgevers : Nat
  voorCentrales : Nat
  deriving DecidableEq, Repr

/-- Art. 46e lid 3: de instemming is er. Leeskeuze: "twee derde van de deelnemers" wordt in stemmen geteld, zoals lid 2 die verdeelt. -/
@[artikel "46e" 2, artikel "46e" 3]
def Sectoroverleg.stemtIn (s : Sectoroverleg) : Instemmingseis → Bool
  | .tweeDerde => decide (2 * (2 * s.stemmenPerKant) ≤ 3 * (s.voorWerkgevers + s.voorCentrales))
  | .meerderheid => decide (2 * s.stemmenPerKant < 2 * (s.voorWerkgevers + s.voorCentrales))

/-- **Geen van beide kanten kan de ander overstemmen.** Zijn alle vakcentrales tegen, dan komt er geen enkel besluit, en andersom ook niet. -/
theorem overleg_beideNodig (n v : Nat) (h : v ≤ n) (h0 : 0 < n) (e : Instemmingseis) :
    (Sectoroverleg.mk n v 0).stemtIn e = false ∧ (Sectoroverleg.mk n 0 v).stemtIn e = false := by
  cases e <;> simp [Sectoroverleg.stemtIn] <;> omega

/-! ## Welke rechter? (art. 46d onder h en i) -/

/-- Art. 46d onder h: de rechtbank waarvan de kantonrechter beslist als het geschil over de ondernemingsraad van deze rechtbank gaat. -/
@[artikel "46d"]
def art46d_h_rechtbank : Rechtbank → Rechtbank
  | .amsterdam => .noordHolland
  | .denHaag => .rotterdam
  | .gelderland => .overijssel
  | .limburg => .oostBrabant
  | .middenNederland => .noordNederland
  | .noordHolland => .amsterdam
  | .noordNederland => .middenNederland
  | .oostBrabant => .zeelandWestBrabant
  | .overijssel => .gelderland
  | .rotterdam => .denHaag
  | .zeelandWestBrabant => .limburg

/-- **Geen rechtbank oordeelt over zichzelf**, elke rechtbank krijgt precies één andere toegewezen, en de zaak blijft binnen hetzelfde ressort. Hoger beroep gaat dus naar
het gewone hof. -/
theorem rechtbank_nooitZelf (r s : Rechtbank) : art46d_h_rechtbank r ≠ r ∧ (art46d_h_rechtbank r).ressort = r.ressort ∧
    (art46d_h_rechtbank r = art46d_h_rechtbank s → r = s) := by
  refine ⟨by cases r <;> decide, by cases r <;> rfl, ?_⟩
  cases r <;> cases s <;> first | exact fun _ => rfl | exact fun h => nomatch h

/-- **In het zuiden gaat het in een kring.** Acht rechtbanken oordelen twee aan twee over elkaar, maar Limburg, Oost-Brabant en Zeeland-West-Brabant niet. -/
theorem rechtbank_kring (r : Rechtbank) : art46d_h_rechtbank (art46d_h_rechtbank r) = r ↔ r.ressort ≠ .sHertogenbosch := by cases r <;> decide

/-- Een verzoek aan de kantonrechter op grond van deze wet, met het artikel waar het staat. -/
@[artikel "6" 4, artikel "13" 1, artikel "15" 1, artikel "18" 4, artikel "20" 7, artikel "21", artikel "27" 4, artikel "36" 1, artikel "36a"]
inductive Kantongrondslag where
  | art6 | art13 | art15 | art18 | art20 | art21 | art27 | art36 | art36a
  deriving DecidableEq, Repr

/-- Art. 46d onder h: alleen "verzoeken als bedoeld in artikelen 27 en 36" gaan naar een andere rechtbank. -/
@[artikel "46d"]
def Kantongrondslag.rechtbank (g : Kantongrondslag) (r : Rechtbank) : Rechtbank :=
  match g with
  | .art27 | .art36 => art46d_h_rechtbank r
  | _ => r

/-- **Voor zeven soorten verzoeken ontbreekt een andere rechter.** Wil een rechtbank een lid van haar ondernemingsraad laten uitsluiten (art. 13), of vraagt een lid opheffing
van geheimhouding (art. 20), dan wijst art. 46d geen andere rechtbank aan. -/
theorem eigenRechtbank (g : Kantongrondslag) (r : Rechtbank) : g.rechtbank r = r ↔ g ≠ .art27 ∧ g ≠ .art36 := by
  cases g <;> simp [Kantongrondslag.rechtbank, (rechtbank_nooitZelf r r).1]

/-- Klaagt een griffiemedewerker met een ambtelijke aanstelling over benadeling, dan gaat de zaak naar een andere kamer (art. 21), maar wel van zijn eigen rechtbank. -/
theorem benadeling_griffie (r : Rechtbank) : art21_rechter true = .andereKamer ∧ Kantongrondslag.art21.rechtbank r = r := ⟨rfl, rfl⟩

/-- Art. 26 lid 1 en 46d onder i: het hof dat over het beroep van een ondernemingsraad oordeelt; `van`: het gerechtshof waarvan het de raad is, als dat zo is. -/
@[artikel "26" 1, artikel "46d"]
def beroepshof (van : Option Gerechtshof) : Gerechtshof := if van = some .amsterdam then .denHaag else .amsterdam

/-- Ook geen gerechtshof oordeelt over zijn eigen ondernemingsraad. -/
theorem beroepshof_nooitZelf (g : Gerechtshof) : beroepshof (some g) ≠ g := by cases g <;> decide

/-! ## Elke eis telt

Laat één eis weg, en de uitkomst verandert. Zo valt het op als een voorwaarde bij het overnemen van de tekst is vergeten. -/

/-- Hoofdstuk VII B geldt bij publiekrechtelijke aanstellingen én bij elke overheidswerkgever, ook als daar iedereen een arbeidsovereenkomst heeft. -/
theorem hoofdstuk7b_wanneer (a w : Bool) : (Overheidsonderneming.mk a w).hoofdstuk7bGeldt = true ↔ a = true ∨ w = true := by cases a <;> cases w <;> decide

/-- Twee derde van tien stemmen is zeven, een meerderheid zes. -/
theorem overleg_drempels : (Sectoroverleg.mk 5 5 2).stemtIn .tweeDerde = true ∧ (Sectoroverleg.mk 5 5 1).stemtIn .tweeDerde = false ∧ (Sectoroverleg.mk 5 5 1).stemtIn .meerderheid = true ∧
    (Sectoroverleg.mk 5 5 0).stemtIn .meerderheid = false := by decide

end Wetgeving.WetOpDeOndernemingsraden
