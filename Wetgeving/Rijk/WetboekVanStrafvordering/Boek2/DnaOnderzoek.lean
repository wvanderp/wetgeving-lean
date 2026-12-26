import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Opsporing
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Artikelnummer
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Aanhouding

/-!
# Wetboek van Strafvordering: DNA-onderzoek en onderzoek naar besmetting (art. 151a–151i, 177b en 195a–195g)

Bron: BWBR0001903, toestand van 1 juli 2026.

De officier van justitie (Boek 2, titel I) en de rechter-commissaris (titel III) hebben hier bijna dezelfde bevoegdheden. Zij staan daarom in
één module; `Opdrachtgever` geeft aan wie handelt.
-/

namespace Wetgeving.WetboekVanStrafvordering

open Wetgeving.WetboekVanStrafrecht (Artikelnr Opsomming)

/-- Wie het onderzoek opdraagt. -/
inductive Opdrachtgever where
  | officier | hulpofficier | rechterCommissaris
  deriving DecidableEq, Repr

/-- De soort DNA-onderzoek. -/
@[artikel "151a" 1, artikel "151d" 1, artikel "151da" 1, artikel "195a" 1, artikel "195f" 1, artikel "195g" 1]
inductive DnaOnderzoek where
  /-- Profielen vergelijken (art. 151a en 195a). -/
  | vergelijken
  /-- Uiterlijke kenmerken van een onbekende verdachte of een onbekend slachtoffer (art. 151d en 195f). -/
  | uiterlijk
  /-- Verwantschap (art. 151da en 195g); `metDatabank`: met profielen die al volgens een wet zijn verwerkt. -/
  | verwantschap (metDatabank : Bool)
  deriving DecidableEq, Repr

/-- Art. 151da lid 3 en 195g lid 3: de misdrijven die onder de acht jaar vallen maar toch genoemd zijn. De onderdelen
(art. 141 lid 2 onder 1°, 181 onder 2°, 241 lid 1, 245 lid 1, 281 lid 1 onder 1°, 300 lid 2 en 3, 301 lid 2) zijn hier hele artikelen; `onderdeel` zegt of het genoemde deel het is. -/
@[artikel "151da" 3, artikel "195g" 3]
def verwantschap_misdrijven : Opsomming := srs!"109, 110, 141, 181, 182, 241, 245, 281, 290, 300, 301"

/-- Art. 151d lid 4, 151da lid 3 en de tegenhangers: mag dit onderzoek bij dit misdrijf?

Lezing: lid 3 van art. 151da zegt "een misdrijf waarop acht jaar of meer staat **en** een van de misdrijven omschreven in …". Letterlijk moeten
beide gelden, maar op bijna alle genoemde misdrijven staat minder dan acht jaar. Hier is "en" een opsomming: het een of het ander. -/
@[artikel "151d" 4, artikel "151da" 3, artikel "195f" 4, artikel "195g" 3]
def DnaOnderzoek.misdrijf (f : Feit) (artikel : Artikelnr) (onderdeel : Bool) : DnaOnderzoek → Bool
  | .vergelijken => true
  | .uiterlijk => f.voorlopigeHechtenis
  | .verwantschap _ => f.jarenOfMeer 8 || (verwantschap_misdrijven.bevat artikel && onderdeel)

/-- Art. 151a lid 1 en 3, 151d lid 1, 151da lid 1 en de tegenhangers: wie mag het opdragen? De hulpofficier alleen een vergelijking met sporen van een
onbekende verdachte, bij aangewezen misdrijven. De officier heeft voor verwantschap met databankprofielen een machtiging nodig. -/
@[artikel "151a" 1, artikel "151a" 3, artikel "151d" 1, artikel "151da" 1, artikel "195a" 1, artikel "195f" 1, artikel "195g" 1]
def DnaOnderzoek.bevoegd (o : DnaOnderzoek) (wie : Opdrachtgever) (machtigingRC onbekendeVerdachte aangewezenMisdrijf : Bool) : Bool :=
  match wie, o with
  | .rechterCommissaris, _ => true
  | .officier, .verwantschap true => machtigingRC
  | .officier, _ => true
  | .hulpofficier, .vergelijken => onbekendeVerdachte && aangewezenMisdrijf
  | .hulpofficier, _ => false

/-- Een uiterlijk kenmerk (art. 151d lid 2 en 195f lid 2). -/
@[artikel "151d" 2, artikel "195f" 2]
inductive UiterlijkKenmerk where
  | geslacht | ras
  | ander (bijAmvbAangewezen : Bool)
  deriving DecidableEq, Repr

@[artikel "151d" 2, artikel "195f" 2]
def UiterlijkKenmerk.toegestaan : UiterlijkKenmerk → Bool
  | .geslacht | .ras => true
  | .ander aangewezen => aangewezen

/-! ## Celmateriaal afnemen -/

/-- Van wie wordt celmateriaal gevraagd of afgenomen? -/
inductive Donor where
  | verdachte
  | derde
  /-- Art. 151da lid 2: een minderjarige die vermoedelijk slachtoffer is van een van de daar genoemde misdrijven. -/
  | minderjarigSlachtoffer
  deriving DecidableEq, Repr

/-- Art. 151da lid 2 en 195g lid 2: de misdrijven waarbij van een minderjarige zonder toestemming celmateriaal kan worden
afgenomen. Art. 195g heeft "250256", zonder scheiding; wij lezen art. 250 en 256, zoals art. 151da. -/
@[artikel "151da" 2, artikel "195g" 2]
def minderjarigSlachtoffer_misdrijven : Opsomming :=
  srs!"197a, 241, 243, 245 t/m 250, 256, 273f, 278, 287, 289 t/m 291"

/-- De afname van celmateriaal. -/
@[artikel "151b" 1, artikel "195d" 1]
structure Celafname where
  donor : Donor
  feit : Feit
  toestemming : Bool
  ernstigeBezwaren : Bool := true
  /-- Art. 126zsa: verdenking van een terroristisch misdrijf en in verzekering gesteld. -/
  terreurInVerzekering : Bool := false
  /-- Art. 151a lid 1: de vingerafdrukken zijn genomen en de identiteit is vastgesteld. -/
  identiteitVastgesteld : Bool := true
  /-- Art. 151b lid 2: gelegenheid gehoord te worden, met raadsman. -/
  gehoord : Bool := true
  machtigingRC : Bool := false
  deriving DecidableEq, Repr

/-- Art. 151a lid 1, 151b lid 1–2, 151da lid 2 en de tegenhangers: mag celmateriaal worden afgenomen? Met schriftelijke toestemming altijd; zonder
toestemming van een verdachte bij een misdrijf van art. 67 lid 1 met ernstige bezwaren, en van een minderjarig slachtoffer op bevel. -/
@[artikel "151a" 1, artikel "151b" 1, artikel "151b" 2, artikel "151da" 2, artikel "195a" 1, artikel "195d" 1, artikel "195d" 2, artikel "195g" 2]
def Celafname.toegestaan (c : Celafname) (doorRC : Bool) : Bool :=
  match c.donor with
  | .verdachte =>
      c.identiteitVastgesteld && (c.toestemming ||
        (c.feit.voorlopigeHechtenis && (c.ernstigeBezwaren || c.terreurInVerzekering) && c.gehoord))
  | .derde => c.toestemming
  | .minderjarigSlachtoffer => c.toestemming || doorRC || c.machtigingRC

/-- **Een derde kan nooit worden gedwongen DNA af te staan**, ook niet door de rechter-commissaris. -/
theorem dna_derdeVrijwillig (c : Celafname) (rc : Bool) (h : c.donor = .derde) (t : c.toestemming = false) : c.toegestaan rc = false := by
  simp [Celafname.toegestaan, h, t]

/-- Art. 151a lid 1: voor een verzoek aan een groep van vijftien of meer derden is een machtiging nodig. In art. 195a, waar de rechter-commissaris zelf
vraagt, ontbreekt die drempel vanzelf. -/
@[artikel "151a" 1]
def dna_groepsverzoek (derden : Nat) (machtigingRC : Bool) : Bool := decide (derden < 15) || machtigingRC

/-- Art. 151a lid 1, laatste zin, en 151b lid 4: onderzoek aan beslagen voorwerpen of anders verkregen materiaal: bij een vermiste derde, of bij de
verdachte om zwaarwegende redenen. -/
@[artikel "151a" 1, artikel "151b" 4, artikel "195a" 1, artikel "195d" 4]
def dna_anderMateriaal (vermist zwaarwegendeRedenen : Bool) (d : Donor) : Bool :=
  match d with
  | .verdachte => zwaarwegendeRedenen
  | _ => vermist

/-- De wijze van afname (art. 151b lid 3 en 195d lid 3). -/
@[artikel "151b" 3, artikel "195d" 3]
inductive Afnamewijze where
  | wangslijmvlies
  /-- Bloed of haarwortels, zo nodig met de sterke arm. -/
  | bloedOfHaarwortels
  deriving DecidableEq, Repr

/-- Art. 151b lid 3: eerst wangslijmvlies; bloed of haar als dat om medische redenen of door verzet onwenselijk is, of niets oplevert. -/
@[artikel "151b" 3, artikel "195d" 3]
def afnamewijze (medischOfVerzet ongeschikt : Bool) : Afnamewijze :=
  if medischOfVerzet || ongeschikt then .bloedOfHaarwortels else .wangslijmvlies

/-! ## Uitslag en tegenonderzoek -/

/-- Het tegenonderzoek (art. 151a lid 4–7, 195a lid 3 en 195b). -/
@[artikel "151a" 6, artikel "195b" 1]
structure DnaTegenonderzoek where
  uitslagMeegedeeld : Dag
  verzoek : Dag
  voldoendeMateriaal : Bool
  /-- Art. 151a lid 4: er was te weinig materiaal voor twee onderzoeken en de verdachte wees zelf de deskundige aan. -/
  eersteDeskundigeDoorVerdachte : Bool := false
  deriving DecidableEq, Repr

/-- Art. 151a lid 4 en 6, 195a lid 3 en 195b lid 1: wordt het verzoek ingewilligd? Binnen veertien dagen en als er genoeg materiaal is. `uitgesloten`: het
geval van lid 10 of art. 195b lid 3; zie `tegenonderzoek_uitgesloten`. Kennisgeving van de uitslag: lid 5. -/
@[artikel "151a" 4, artikel "151a" 5, artikel "151a" 6, artikel "195a" 3, artikel "195a" 4, artikel "195b" 1, artikel "195b" 3]
def DnaTegenonderzoek.inwilligen (t : DnaTegenonderzoek) (uitgesloten : Bool) : Bool :=
  tijdig t.uitslagMeegedeeld 14 t.verzoek && t.voldoendeMateriaal && !t.eersteDeskundigeDoorVerdachte && !uitgesloten

/-- De bepaling waarvan de toepassing het tegenonderzoek uitsluit (art. 151a lid 10 en 195b lid 3).

**De twee tegenhangers noemen een ander artikel**: het ene art. 232 (het verhoor van de deskundige), het andere art. 228 lid 4 (de deskundige die
namens de verdachte meekijkt). Alleen het tweede is een vervanging voor een tegenonderzoek; de eerste verwijzing past bij een oudere
nummering. -/
@[artikel "151a" 10, artikel "195b" 3]
def tegenonderzoek_uitgesloten : Opdrachtgever → String
  | .rechterCommissaris => "228 lid 4"
  | _ => "232"

example : tegenonderzoek_uitgesloten .officier ≠ tegenonderzoek_uitgesloten .rechterCommissaris := by decide

/-- Art. 151a lid 7 en 195b lid 2: de verdachte betaalt een deel als het tegenonderzoek het eerste bevestigt. -/
@[artikel "151a" 7, artikel "195b" 2, artikel "151f" 4]
def tegenonderzoek_kosten (bevestigt : Bool) : Bool := bevestigt

/-- Art. 151a lid 8 en 195a lid 5: waarvoor profielen worden verwerkt. -/
@[artikel "151a" 8, artikel "195a" 5]
inductive Profieldoel where
  | voorkomen | opsporen | vervolgen | berechten | identiteitLijk | anders
  deriving DecidableEq, Repr

@[artikel "151a" 8, artikel "195a" 5]
def Profieldoel.toegestaan (d : Profieldoel) : Bool := d != .anders

/-- Art. 151a lid 2, 9 en 11, 151b lid 5, 151d lid 3 en 5, 151da lid 4 en de tegenhangers: een deskundige van een aangewezen laboratorium, de regels over
deskundigen (art. 227–236), en algemene maatregelen van bestuur die, waar de wet dat zegt, pas vier weken na overlegging aan beide Kamers worden
voorgedragen. -/
@[artikel "151a" 2, artikel "151a" 9, artikel "151a" 11, artikel "151b" 5, artikel "151d" 3, artikel "151d" 5, artikel "151da" 4, artikel "195a" 2,
  artikel "195a" 6, artikel "195c", artikel "195d" 5, artikel "195f" 3, artikel "195f" 5, artikel "195g" 4]
def dna_voordrachtVanaf (overgelegd : Dag) (voorhang : Bool) : Dag := if voorhang then overgelegd + 28 else overgelegd

/-- De Kamers krijgen voor de regels over slachtoffergegevens in het dossier (art. 149a lid 6) evenveel tijd als voor die over DNA-onderzoek. -/
theorem voorhang_alsDna (overgelegd : Dag) : art149a_voordrachtVanaf overgelegd = dna_voordrachtVanaf overgelegd true := rfl

/-! ## Onderzoek naar besmetting (art. 151e–151i en 177b) -/

/-- Een onderzoek of een slachtoffer door het misdrijf met een ernstige ziekte is besmet (art. 151e). -/
@[artikel "151e" 1, artikel "151e" 2]
structure Besmettingsonderzoek where
  /-- Aanwijzingen dat besmetting met een aangewezen ziekte kan hebben plaatsgevonden. -/
  aanwijzingen : Bool
  toestemming : Bool
  machtigingRC : Bool := false
  deriving DecidableEq, Repr

/-- Art. 151e lid 1 en 2: mag bloed worden afgenomen? Ook van een ander dan de verdachte, en ook tegen zijn wil, met machtiging. -/
@[artikel "151e" 1, artikel "151e" 2, artikel "151e" 3, artikel "151e" 4]
def Besmettingsonderzoek.afname (b : Besmettingsonderzoek) : Bool := b.aanwijzingen && (b.toestemming || b.machtigingRC)

/-- **Voor een ziekte kan een derde wel tot afname worden gedwongen, voor DNA niet.** -/
theorem besmetting_derdeGedwongen (f : Feit) :
    ({ aanwijzingen := true, toestemming := false, machtigingRC := true } : Besmettingsonderzoek).afname = true ∧
      ({ donor := .derde, feit := f, toestemming := false, machtigingRC := true } : Celafname).toegestaan true = false := by
  simp [Besmettingsonderzoek.afname, Celafname.toegestaan]

/-- Art. 151e lid 5: onderzoek aan al gevonden of ander materiaal. Ander materiaal alleen van een bekende verdachte en om zwaarwegende redenen, nooit
van een bekende niet-verdachte. -/
@[artikel "151e" 5, artikel "151e" 6]
def art151e_anderMateriaal (aangetroffen bekendeVerdachte zwaarwegend : Bool) : Bool := aangetroffen || (bekendeVerdachte && zwaarwegend)

/-- Art. 151f: opdracht aan een aangewezen laboratorium; uitslag alleen aan wie erom vraagt; tegenonderzoek binnen veertien dagen.

Lid 1 verwijst voor de aanwijzing van het laboratorium naar "het vijfde lid". Dat lid noemt alleen nadere regels. -/
@[artikel "151f" 1, artikel "151f" 2, artikel "151f" 3, artikel "151f" 5]
def art151f_tegenonderzoekTot (uitslag : Dag) : Dag := uitersteDag uitslag 14

/-- Art. 151g lid 1 en 2: het slachtoffer kan om het onderzoek vragen; de officier beslist gemotiveerd binnen twaalf uur. -/
@[artikel "151g" 1, artikel "151g" 2]
def art151g_opTijd (urenTotBeslissing : Nat) : Bool := decide (urenTotBeslissing ≤ 12)

/-- Art. 151g lid 3 en 177b: na een weigering kan het slachtoffer naar de rechter-commissaris, die alle betrokkenen de gelegenheid geeft gehoord te
worden en dan weigert of beveelt. -/
@[artikel "151g" 3, artikel "177b" 1, artikel "177b" 2, artikel "177b" 3, artikel "177b" 4, artikel "177b" 5]
def art177b_ontvankelijk (geweigerdDoorOfficier schriftelijk : Bool) : Bool := geweigerdDoorOfficier && schriftelijk

/-- Art. 151h lid 1: een tweede test na een negatieve uitslag: drie tot zes maanden na de eerste. -/
@[artikel "151h" 1]
def art151h_tweedeTest (eersteNegatief : Bool) (eersteTest nu : Dag) : Bool :=
  eersteNegatief && decide (eersteTest + art136_maand 3 ≤ nu) && decide (nu ≤ eersteTest + art136_maand 6)

/-- Art. 151h lid 2: wie weigert, kan worden aangehouden; hij komt vrij zodra het monster is afgenomen, en uiterlijk na zes uur (`minuten`). -/
@[artikel "151h" 2, artikel "151h" 3, artikel "151h" 4]
def art151h_vasthouden (monsterAfgenomen : Bool) (minuten : Nat) : Bool := !monsterAfgenomen && decide (minuten ≤ uur 6)

/-- Art. 151i: is de uitslag positief en raakt het slachtoffer besmet, dan kan worden onderzocht of de ziekte is overgedragen. -/
@[artikel "151i" 1, artikel "151i" 2, artikel "151i" 3]
def art151i_overdracht (uitslagPositief slachtofferBesmet : Bool) : Bool := uitslagPositief && slachtofferBesmet

end Wetgeving.WetboekVanStrafvordering
