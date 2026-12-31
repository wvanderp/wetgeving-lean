import Basis.Verwijzing
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H01.AlgemeneBepalingen
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H07.Ligplaats

/-!
# Binnenvaartpolitiereglement, hoofdstuk 9 en bijlagen 9, 10 en 14–18: rijksvaarwegen

Bron en keuzes: zie `H01/Begrippen`. Hoofdstuk 9 geldt op de rijksvaarwegen onder art. 2 lid 1
en 3 van het Vaststellingsbesluit Binnenvaartpolitiereglement en op de vaarwegen van bijlage 10
(art. 9.01).

De bijlagen zijn lijsten van vaarwegen, hier letterlijk overgenomen (zonder het nummer en de
puntkomma). Een vaarweg is een naam; of een plaats op een genoemde vaarweg ligt, is invoer
(`Vaarwegligging`).
-/

namespace Wetgeving.Binnenvaartpolitiereglement

/-! ## De bijlagen -/

/-- Bijlage 9: marifoonverplichting en radarvaart (art. 4.05 lid 3 en 4, 6.29 lid 3, 6.33 lid 2,
9.07 lid 2). -/
def bijlage9 : List String :=
  ["de Maasmond, alsmede de havens aan deze vaarweg",
   "de Nieuwe Waterweg, alsmede de havens aan deze vaarweg",
   "het Scheur",
   "de Nieuwe Maas, alsmede de havens aan deze vaarweg",
   "de Koningshaven, alsmede de havens aan deze vaarweg",
   "de Hollandsche IJssel",
   "het Zuiddiepje, alsmede de havens aan deze vaarweg",
   "de Oude Maas, alsmede de havens aan deze vaarweg",
   "het Hartelkanaal, alsmede de havens aan deze vaarweg",
   "Hartelhaven",
   "het Calandkanaal, alsmede de havens aan deze vaarweg",
   "het Beerkanaal, alsmede de havens aan deze vaarweg",
   "het Yangtzekanaal alsmede de havens aan deze vaarweg",
   "de Noord",
   "de Beneden-Merwede",
   "de Boven-Merwede",
   "de Nieuwe Merwede",
   "de Dordtsche Kil en daarop aansluitend de vaarweg naar het Industrie- en Havenschap Moerdijk, alsmede de havens aan deze vaarwegen en de haven van dat Industrie- en Havenschap",
   "het Zuid-Hollandsch Diep",
   "het Hollandsch Diep",
   "de Schelde-Rijnverbinding",
   "het Volkerak, het Zuid-Vlije en de Krammer beoosten de Krammersluizen",
   "het vaarwater van de Krammer, Zijpe, Keeten en Oosterschelde tussen de Krammersluizen en de ingang van het Kanaal door Zuid-Beveland",
   "het Kanaal door Zuid-Beveland",
   "het Noordzeekanaal en de zijkanalen daarvan met inbegrip van de Voorzaan noordwaarts tot aan de Zaansluizen en het IJ, alsmede de havens aan deze vaarwegen",
   "de vaarweg ten westen van de Noordzeesluizen te IJmuiden, met inbegrip van de daaraan gelegen havens",
   "het Afgesloten-IJ",
   "het betonde vaarwater van het Buiten-IJ",
   "het Amsterdam-Rijnkanaal",
   "het Lekkanaal",
   "de Geldersche IJssel",
   "de Twenthekanalen",
   "het Keteldiep",
   "de vaarweg tussen de zee en de haven van Den Helder, alsmede deze haven",
   "de vaarwegen tussen de zee en de havens aan de Waddenzee, alsmede de havens, niet zijnde voorhavens van sluizen",
   "de havens van Termunten, van Delfzijl, van Hefshuizen (Eemshaven) en van Scheveningen",
   "de havens en voorhavens die met de Westerschelde in open verbinding staan",
   "het Zwarte Water",
   "het Meppeler Diep",
   "de Maas",
   "de Bergse Maas",
   "de Amer",
   "het Maas-Waalkanaal",
   "Prinses Margrietkanaal",
   "Van Starkenborghkanaal",
   "Eemskanaal"]

/-- Bijlage 10: de vaarwegen van art. 9.01 naast de rijksvaarwegen. -/
def bijlage10 : List String :=
  ["het Calandkanaal, alsmede de havens aan deze vaarweg",
   "het Beerkanaal, alsmede de havens aan deze vaarweg",
   "het Hartelkanaal, alsmede de havens aan deze vaarweg",
   "het Yangtzekanaal, alsmede de havens aan deze vaarweg",
   "de Zuid-Willemsvaart vanaf sluis 19 tot de splitsing bij de doorgaande route sluis Bosscherveld-Smeermaas",
   "haven Oudeschild",
   "het Oosterhornkanaal"]

/-- Bijlage 14 onder a: ligplaats nemen verboden (art. 9.03 lid 1). -/
def bijlage14a : List String :=
  ["de Oude Maas",
   "het Spui en de Beningen",
   "de Noord, met inbegrip van de Rietbaan",
   "de Boven-Merwede",
   "de Beneden-Merwede",
   "de Nieuwe Merwede",
   "de Dordtsche Kil",
   "het tot de hoofdbetonning behorende betonde vaarwater van het Hollandsch Diep en het Haringvliet",
   "de Nieuwe Maas",
   "het Scheur",
   "de Nieuwe Waterweg",
   "de Maasmond",
   "de Schelde-Rijnverbinding",
   "het Kanaal door Zuid-Beveland",
   "het Veerse Meer",
   "de tot de hoofdbetonning behorende betonde vaarwaters van het Volkerak, de Zuid-Vlije, het Krammer, het Keeten, het Mastgat en het Zijpe",
   "van de Oosterschelde: het Engelsche Vaarwater, de Witte Tonnen Vlije, het gedeelte van het Brabantsche Vaarwater ten zuiden van de Witte Tonnen Vlije en de Aanloop Wemeldinge",
   "van het Zoommeer: het Tholense Gat, het Bergsche Diep en de Nieuwe Haven",
   "het Julianakanaal",
   "het Kanaal Wessem-Nederweert",
   "de Noordervaart",
   "het Kanaal Zutphen-Enschede met het Zijkanaal naar Almelo",
   "het Zwolle-IJsselkanaal",
   "het Meppelerdiep",
   "het Amsterdam-Rijnkanaal",
   "het Lekkanaal",
   "het Merwedekanaal (benoorden de Lek)",
   "de Binnen- en Buitenhaven te Stellendam",
   "het betonde vaarwater in het IJsselmeer, Markermeer en de Gouwzee",
   "het betonde vaarwater in de Randmeren",
   "het Buiten-IJ",
   "het Afgesloten-IJ",
   "de Binnen- en Buitentoeleidingskanalen en de Binnen- en Buitenspuikanalen naar de Noordzeesluizen te IJmuiden",
   "de Zijkanalen B, C, D, E, G en H; Zijkanaal G slechts over een lengte van 1.000 m gemeten uit de as van het Noordzeekanaal",
   "de vaarweg ten westen van de Noordzeesluizen te IJmuiden, met inbegrip van de daaraan gelegen havens",
   "de Veerhaven te Terneuzen",
   "het Maas-Waalkanaal",
   "het Kanaal van Sint Andries",
   "het Lateraalkanaal Linne-Buggenum",
   "het Verbindingskanaal in het Bossche Veld",
   "de Zuid-Willemsvaart, met inbegrip van de Gekanaliseerde Dieze en het kanaal Engelen-Henriëttewaard",
   "het Máximakanaal",
   "de Maas",
   "de Bergsche Maas",
   "het Wilhelminakanaal",
   "het Markkanaal",
   "de Gekanaliseerde Dieze",
   "de Donge van km 0,00 tot km 0,93",
   "het Krabbersgat",
   "het Oostvaardersdiep",
   "het Noordzeekanaal",
   "de Geldersche IJssel, met inbegrip van de daarbij behorende oude rivierarmen en aangetakte zijwateren, voorzover in beheer bij het Rijk",
   "het Keteldiep",
   "het Zwarte Water",
   "het Prinses Margrietkanaal",
   "het Van Starkenborghkanaal",
   "het Eemskanaal",
   "de Hollandsche IJssel",
   "het Wantij van Riedijkshaven (kmr 0.00) tot Ottersluis (kmr 7.065)",
   "de Amer"]

/-- Bijlage 14 onder b: uitzondering voor kleine schepen (art. 9.03 lid 5). -/
def bijlage14b : List String :=
  ["het Oostvaardersdiep",
   "het Veerse Meer",
   "Het Spui en de Beningen",
   "Het Wantij van Prins Hendrikbrug (kmr 0.850) tot Ottersluis (kmr 7.065)"]

/-- Bijlage 15 onder a: kleine schepen alleen met motor (art. 9.04 lid 1). -/
def bijlage15a : List String :=
  ["de vaarweg ten westen van de Noordzeesluizen te IJmuiden, met inbegrip van de daaraan gelegen havens",
   "het Noordzeekanaal",
   "de Noord",
   "de Oude Maas",
   "de Dordtsche Kil",
   "het Kanaal door Zuid-Beveland",
   "het Brabantsche Vaarwater",
   "de Witte Tonnen Vlije",
   "de Schelde-Rijnverbinding",
   "het Kanaal van Sint Andries",
   "de Boven-Merwede",
   "de Beneden-Merwede",
   "de Gekanaliseerde Maas van Maastricht (kmr 12,000) tot Borgharen",
   "het Julianakanaal",
   "de Waal",
   "de Boven-Rijn",
   "het Pannerdensch Kanaal",
   "de Neder-Rijn tot kmr 886",
   "de Geldersche IJssel vanaf de IJsselkop tot aan de monding van het Twenthekanaal",
   "het Amsterdam-Rijnkanaal",
   "het Lekkanaal",
   "het betonde vaarwater van het Buiten-IJ",
   "het Afgesloten-IJ",
   "de Nieuwe Maas",
   "het Scheur",
   "de Nieuwe Waterweg",
   "de Maasmond",
   "het Calandkanaal",
   "het Beerkanaal",
   "de Koningshaven",
   "het Zuiddiepje",
   "het betonde hoofdvaarwater van de Nieuwe Merwede",
   "het betonde hoofdvaarwater van het Hollandsch Diep",
   "de Veerhaven te Terneuzen",
   "het Prinses Margrietkanaal",
   "het Van Starkenborghkanaal",
   "het Eemskanaal"]

/-- Bijlage 15 onder b: radarreflector bij slecht zicht (art. 9.04 lid 6). -/
def bijlage15b : List String :=
  ["het Noordzeekanaal en de zijkanalen daarvan met inbegrip van de Voorzaan noordwaarts tot aan de Zaansluizen en het IJ, alsmede de havens aan deze vaarwegen",
   "de Maasmond, de Nieuwe Waterweg, het Scheur, de Nieuwe Maas, het Beerkanaal, het Calandkanaal, het Hartelkanaal en het Yangtzekanaal, alsmede de havens aan deze vaarwegen",
   "de Noord, de Oude Maas, de Dordtsche Kil, daarop aansluitend de vaarweg naar het Industrie- en Havenschap Moerdijk, alsmede de havens aan deze vaarwegen en de haven van dat Industrie- en Havenschap",
   "de vaarweg tussen de zee en de haven van Den Helder, alsmede deze haven",
   "de vaarwegen tussen de zee en de havens aan de Waddenzee, alsmede deze havens, niet zijnde voorhavens van sluizen",
   "de havens van Termunten, van Delfzijl, van de gemeente Eemsmond (Eemshaven) en van Scheveningen",
   "de havens en voorhavens die met de Westerschelde in open verbinding staan",
   "de Boven-Merwede",
   "de Beneden-Merwede",
   "de Nieuwe Merwede",
   "het betonde vaarwater van het Hollandsch Diep",
   "het Volkerak",
   "het Zuid-Vlije",
   "de Krammer",
   "het Mastgat",
   "het Keeten",
   "de Oosterschelde",
   "het Amsterdam-Rijnkanaal",
   "het Lekkanaal",
   "het Prinses Margrietkanaal",
   "het Van Starkenborghkanaal",
   "het Eemskanaal"]

/-- Bijlage 16: zeilplanken verboden op de doorgaande vaart (art. 9.05 lid 1). -/
def bijlage16 : List String :=
  ["het Lateraalkanaal Linne-Buggenum",
   "de Gekanaliseerde Maas te Maastricht van kmr 8,800-12,000",
   "het Maas-Waalkanaal",
   "de Gekanaliseerde Maas benedenstrooms van Maasbracht tot aan het splitsingspunt met de voorhaven van de sluis te Heumen, met uitzondering van het gedeelte van de sluis te Linne tot de sluis nabij Roermond",
   "de Bergsche Maas",
   "het betonde vaarwater van de Nieuwe Merwede",
   "het betonde vaarwater van het Hollandsch Diep",
   "de Schelde-Rijnverbinding",
   "het Kanaal door Zuid-Beveland",
   "het Brabantsche Vaarwater",
   "de Witte Tonnen Vlije",
   "het betonde vaarwater van: het Volkerak, het Zuid-Vlije, de Krammer, het Zijpe, het Mastgat en het Keeten",
   "de Oosterschelde tussen Wemeldinge en de zuidelijke inloop van het Brabantsche Vaarwater",
   "de Lek vanaf de bovenstroomse zijde van het splitsingspunt met het Lekkanaal",
   "de Hollandsche IJssel benedenstrooms van de voorhaven van de Julianasluis",
   "de Buiten-, Voor- en Binnenhavens behorende bij de sluizen in de Afsluitdijk",
   "het Krabbersgat",
   "het Oostvaardersdiep",
   "de Dordtsche Kil",
   "de Beneden-Merwede",
   "de Boven-Merwede",
   "het Lekkanaal",
   "het Amsterdam-Rijnkanaal",
   "de Geldersche IJssel vanaf de IJsselkop tot aan de monding van het Twenthekanaal",
   "de Oude Maas",
   "de Noord",
   "de Nieuwe Maas",
   "het Scheur",
   "de Nieuwe Waterweg",
   "het Prinses Margrietkanaal",
   "het Van Starkenborghkanaal",
   "het Eemskanaal",
   "het Noordzeekanaal",
   "het Afgesloten IJ",
   "de buiten-, voor- en binnenhavens en spuikanalen behorende bij de Houtribsluizen",
   "de vaarweg Amsterdam – Lemmer"]

/-- Bijlage 17 onder a–f: manoeuvreerbaarheid (art. 9.06 lid 1 en 3–7). -/
def bijlage17a : List String :=
  ["het Hartelkanaal",
   "de Nieuwe Maas",
   "de Oude Maas",
   "de Dordtse Kil",
   "het Hollandsch Diep",
   "de Nieuwe Merwede",
   "de Beneden-Merwede",
   "de Boven-Merwede",
   "de Amer"]
def bijlage17b : List String :=
  ["de Schelde-Rijnverbinding",
   "het Kanaal door Zuid-Beveland",
   "het Veerse Meer",
   "het Brabantsche Vaarwater",
   "de Witte Tonnen Vlije",
   "het Afgesloten-IJ",
   "het Buiten-IJ"]
def bijlage17c : List String :=
  ["de Twenthekanalen",
   "het Zwolle-IJsselkanaal",
   "het Meppelerdiep, vanaf het Zwarte Water tot aan de Kaapbrug",
   "het Zwarte Water",
   "het Zwolsche Diep",
   "het Zwanendiep",
   "het Ramsdiep",
   "de Geldersche IJssel",
   "het Keteldiep",
   "het Prinses Margrietkanaal",
   "het Van Starkenborghkanaal",
   "het Eemskanaal"]
def bijlage17d : List String :=
  ["de Maas, tussen km 67,7 en km 226,50",
   "het Julianakanaal, tussen km 34,2 en km 36,6",
   "het Maas-Waalkanaal, tussen de aansluiting aan de Maas en de sluis te Weurt"]
def bijlage17e : List String :=
  ["Zuid-Willemsvaart, sluis 4 tot Gekanaliseerde Dieze"]
def bijlage17f : List String :=
  ["Julianakanaal",
   "Verbindingskanaal in het Bossche Veld"]

/-- Bijlage 18: varend bunkeren verboden (art. 9.08). -/
def bijlage18 : List String :=
  ["de Waddenzee",
   "de Oosterschelde (met inbegrip van de Zandkreek), het Keeten, het Mastgat, het Zijpe en het Krammer bewesten de Krammersluizen",
   "het Afgesloten IJ tussen Stenen hoofd en boei IJ 11"]

/-- Bevinding: de bijlagen spellen dezelfde vaarwegen verschillend: "de Bergsche Maas"
(bijlage 14, 16) en "de Bergse Maas" (bijlage 9), "het Meppelerdiep" (bijlage 14) en "het Meppeler
Diep" (bijlage 9), "de Dordtsche Kil" en "de Dordtse Kil" (bijlage 17). Zoeken op naam vraagt dus
een vaste lijst van varianten. -/
theorem bijlagen_spelling :
    bijlage9.contains "de Bergse Maas" = true ∧ bijlage14a.contains "de Bergsche Maas" = true ∧
      bijlage17a.contains "de Dordtse Kil" = true ∧ bijlage14a.contains "de Dordtsche Kil" = true :=
  by decide

/-! ## Art. 9.01 en 9.02 -/

/-- Art. 9.01: waar hoofdstuk 9 geldt. -/
@[artikel "9.01"]
structure Vaarwegligging where
  /-- Een vaarweg onder art. 2 lid 1 of 3 van het Vaststellingsbesluit, in beheer bij het Rijk. -/
  rijksvaarweg : Bool
  /-- De namen van de bijlagen waarin de vaarweg staat ("9", "10", "14a", …). -/
  bijlagen : List String := []
  deriving DecidableEq, Repr

def Vaarwegligging.in_ (l : Vaarwegligging) (b : String) : Bool := l.bijlagen.contains b

@[artikel "9.01"]
def art9_01_vanToepassing (l : Vaarwegligging) : Bool := l.rijksvaarweg || l.in_ "10"

/-- Art. 9.02 lid 1: houdt zich aan de grootste lengte, breedte en diepgang van de ministeriële
regeling. Lid 2: een vergunning voor een bijzonder transport die de afmetingen op de route
meeneemt, telt als voldoen. Lid 3: ontheffing. -/
@[artikel "9.02" 1]
def art9_02_nageleefd (binnenMaten vergunningBijzonderTransport ontheffing : Bool) : Bool :=
  binnenMaten || vergunningBijzonderTransport || ontheffing

/-- Wie met een vergunning voor een bijzonder transport vaart, hoeft voor zijn maten geen aparte ontheffing (9.02 lid 2 naast 1.21 lid 2). -/
theorem art9_02_bijzonderTransport (vergunning voorwaarden schipper : Bool) (h : art1_21_toegestaan true vergunning voorwaarden schipper = true) :
    art9_02_nageleefd false vergunning false = true := by
  simp only [art1_21_toegestaan, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  simp [art9_02_nageleefd, h.1.1]

/-! ## Art. 9.03: ligplaats nemen -/

/-- Art. 9.03 lid 3: termijnen in uren voor vlucht-, overnachtings- en werkhavens. -/
@[artikel "9.03" 3]
structure Verblijf where
  /-- Begin en einde in uren. -/
  begin : Nat
  einde : Nat
  deriving DecidableEq, Repr

/-- Art. 9.03 lid 3: verplaatsen over minder dan 500 m beëindigt het ligplaats nemen niet. Twee
verblijven gelden als één als de verplaatsing korter is dan 500 m. -/
@[artikel "9.03" 3]
def art9_03_lid3_samenvoegen (a b : Verblijf) (verplaatsing : Meter) : Option Verblijf :=
  if verplaatsing < 500 then some ⟨a.begin, b.einde⟩ else none

/-- Art. 9.03 lid 3 onder a: niet langer dan drie achtereenvolgende dagen (72 uur). Onder b: niet
binnen twaalf uur daarna opnieuw. Behoudens toestemming. -/
@[artikel "9.03" 3]
def art9_03_lid3_overtreding (eerste : Verblijf) (tweede : Option Verblijf) (toestemming : Bool) :
    Bool :=
  !toestemming &&
    (decide (72 < eerste.einde - eerste.begin) ||
      match tweede with
      | some t => decide (t.begin < eerste.einde + 12)
      | none => false)

/-- **Een eindje verhalen helpt niet.** Wie na drie dagen minder dan 500 m verderop gaat liggen, ligt er nog steeds. Vanaf 500 m is het een nieuw verblijf, maar dat mag pas na
twaalf uur beginnen. -/
theorem art9_03_lid3_verhalen :
    (art9_03_lid3_samenvoegen ⟨0, 72⟩ ⟨72, 80⟩ 499).map (art9_03_lid3_overtreding · none false) = some true ∧
      art9_03_lid3_samenvoegen ⟨0, 72⟩ ⟨72, 80⟩ 500 = none ∧ art9_03_lid3_overtreding ⟨0, 72⟩ none false = false ∧
      art9_03_lid3_overtreding ⟨0, 72⟩ (some ⟨83, 90⟩) false = true ∧ art9_03_lid3_overtreding ⟨0, 72⟩ (some ⟨84, 90⟩) false = false := by decide

/-- Art. 9.03 lid 1, 5 en 6: ligplaats nemen (ankeren en meren) op een vaarweg van bijlage 14
onder a. Lid 5: niet voor een klein schip op een veilige plaats buiten het vaarwater voor de
doorgaande scheepvaart, op de vaarwegen van bijlage 14 onder b. Lid 6: ontheffing. -/
@[artikel "9.03" 1]
def art9_03_lid1_overtreding (l : Vaarwegligging) (klein veiligBuitenVaarwater ontheffing : Bool) :
    Bool :=
  art9_01_vanToepassing l && l.in_ "14a" && !ontheffing &&
    !(klein && veiligBuitenVaarwater && l.in_ "14b")

/-- Bevinding: op de Oude Maas (alleen onder a) mag ook een klein schip nergens ligplaats nemen, ook niet in een luwe kreek buiten het vaarwater. -/
theorem art9_03_oudeMaasKleinSchip :
    art9_03_lid1_overtreding ⟨true, ["14a"]⟩ true true false = true := rfl

/-- **Op het Spui, de Beningen en het grootste deel van het Wantij mag een klein schip sinds 2025 wel liggen**, als dat veilig is en buiten het
doorgaande vaarwater. Voor een groot schip, of midden in het vaarwater, blijft het verboden. -/
theorem art9_03_spuiKleinSchip (klein veilig : Bool) :
    art9_03_lid1_overtreding ⟨true, ["14a", "14b"]⟩ klein veilig false = !(klein && veilig) := by
  cases klein <;> cases veilig <;> rfl

/-- **Bevinding: het Wantij begint in de twee lijsten op een andere plek.** Het verbod geldt vanaf de Riedijkshaven (kmr 0.00), de uitzondering voor kleine
schepen pas vanaf de Prins Hendrikbrug (kmr 0.850). Op de eerste 850 meter mag een klein schip dus niet liggen. De nota van toelichting noemt "het
zuidelijke deel", dus dit lijkt bedoeld. Onder b beginnen de nieuwe onderdelen bovendien met een hoofdletter, zodat zoeken op naam mislukt. -/
theorem bijlage14_wantij :
    bijlage14a.contains "het Wantij van Riedijkshaven (kmr 0.00) tot Ottersluis (kmr 7.065)" = true ∧
      bijlage14b.contains "Het Wantij van Prins Hendrikbrug (kmr 0.850) tot Ottersluis (kmr 7.065)" = true ∧
      bijlage14a.contains "het Spui en de Beningen" = true ∧ bijlage14b.contains "het Spui en de Beningen" = false := by decide

/-- Art. 9.03 lid 6, tweede volzin: het verbod op spudpalen van art. 7.03 lid 1 onder a, op een vaarweg waar art. 9.03 lid 1 ankeren verbiedt. Dezelfde
ontheffing geldt voor beide. -/
@[artikel "9.03" 6]
def art9_03_lid6_spudpalenVerboden (l : Vaarwegligging) (klein veiligBuitenVaarwater ontheffing tekenA6 tekenE6_1 : Bool) : Bool :=
  art7_03_overtreding true (art9_03_lid1_overtreding l klein veiligBuitenVaarwater ontheffing) tekenA6 false tekenE6_1

/-- **Met een ontheffing voor de ligplaats mogen ook de spudpalen omlaag**, tenzij er een ankerverbodsbord A.6 staat. -/
theorem art9_03_lid6_ontheffing (l : Vaarwegligging) (k v a6 e : Bool) : art9_03_lid6_spudpalenVerboden l k v true a6 e = a6 := by
  simp [art9_03_lid6_spudpalenVerboden, art9_03_lid1_overtreding, art7_03_overtreding]

/-- Art. 9.03 lid 2: waar ligplaats nemen mag, geen herstelwerkzaamheden en geen laden, lossen of ventileren naar de atmosfeer zonder toestemming. Tot 2025
stond er "ontgassen". Toestemming voor ventileren neemt het verbod van art. 4 Scheepsafvalstoffenbesluit Rijn- en binnenvaart niet weg; dat besluit staat
nog niet in Lean. Lid 4: een groot duwstel (art. 9.06 lid 1) alleen samenstellen of
ontkoppelen op aangewezen plaatsen. -/
@[artikel "9.03" 2]
inductive Art9_03_Handeling where
  | herstel | laden | lossen | ventileren
  deriving DecidableEq, Repr

@[artikel "9.03" 2]
def art9_03_lid2_overtreding (_ : Art9_03_Handeling) (toestemming : Bool) : Bool := !toestemming

/-! ## Art. 9.04 en 9.05: kleine schepen en zeilplanken -/

/-- Art. 9.04 lid 1, 4 en 5: op de vaarwegen van bijlage 15 onder a vaart een klein schip alleen
met een motor die direct gereed is en ten minste 6 km per uur ten opzichte van het water kan
handhaven. Lid 4: niet voor een schip dat door spierkracht wordt voortbewogen (behalve ten
westen van de sluizen van IJmuiden, waar lid 5 ontheffing toelaat). -/
@[artikel "9.04" 1]
def art9_04_lid1_overtreding (l : Vaarwegligging) (v : Vaartuig) (motorGereed : Bool)
    (handhaafbareSnelheid : MPerUur) (westIJmuiden ontheffing : Bool) : Bool :=
  art9_01_vanToepassing l && l.in_ "15a" && art1_01_A4_kleinSchip v &&
    !(motorGereed && decide (kmPerUur 6 ≤ handhaafbareSnelheid)) &&
    !(spierkrachtschip v && (!westIJmuiden || ontheffing))

/-- Een kano mag de Oude Maas op, een zeilboot zonder motor niet. -/
example : art9_04_lid1_overtreding ⟨true, ["15a"]⟩
    { lengte := 500, voortbeweging := .spierkracht } false 0 false false = false := rfl
example : art9_04_lid1_overtreding ⟨true, ["15a"]⟩
    { lengte := 700, voortbeweging := .zeil } false 0 false false = true := rfl

/-- Art. 9.04 lid 2: op de vaarwegen van lid 1, behalve Waal, Boven-Rijn, Geldersche IJssel,
Neder-Rijn en Pannerdensch Kanaal, houdt een klein schip zo veel mogelijk stuurboord. Lid 3: niet
opkruisen. Lid 6: op bijlage 15 onder b een radarreflector bij slecht zicht (varend of geankerd).
-/
@[artikel "9.04" 2]
def art9_04_lid2_stuurboordPlicht (l : Vaarwegligging) (rivierUitgezonderd : Bool) : Bool :=
  art9_01_vanToepassing l && l.in_ "15a" && !rivierUitgezonderd

@[artikel "9.04" 6]
def art9_04_lid6_radarreflectorVereist (l : Vaarwegligging) (klein slechtZicht : Bool)
    (t : Toestand) : Bool :=
  art9_01_vanToepassing l && l.in_ "15b" && klein && slechtZicht && (t == .varend || t == .tenAnker)

/-- **Een kano mag zonder motor de Oude Maas op, maar moet wel rechts varen** (lid 4 heft alleen lid 1 op). -/
theorem art9_04_kano :
    let oudeMaas : Vaarwegligging := ⟨true, ["15a"]⟩
    art9_04_lid1_overtreding oudeMaas { lengte := 500, voortbeweging := .spierkracht } false 0 false false = false ∧
      art9_04_lid2_stuurboordPlicht oudeMaas false = true ∧
      art9_04_lid1_overtreding oudeMaas { lengte := 700, voortbeweging := .zeil } false 0 false false = true := by decide

/-- De radarreflector is voor wie in het vaarwater is: varend of voor anker, niet gemeerd aan de kant (lid 6). -/
theorem art9_04_lid6_gemeerd (z : Bool) :
    art9_04_lid6_radarreflectorVereist ⟨true, ["15b"]⟩ true z .gemeerd = false ∧ art9_04_lid6_radarreflectorVereist ⟨true, ["15b"]⟩ true z .tenAnker = z := by
  cases z <;> decide

/-- Art. 9.05 lid 1: geen zeilplank op de doorgaande vaart van de vaarwegen van bijlage 16
(onverminderd art. 9.04 lid 1, dat een zeilplank als klein schip zonder motor al weert van
bijlage 15). Lid 2: varen met een door een vlieger voortbewogen plank of klein schip
(kitesurfen) is verboden; lid 3: behalve overdag op door de bevoegde autoriteit aangewezen
vaarwegen. -/
@[artikel "9.05" 1]
def art9_05_overtreding (l : Vaarwegligging) (zeilplank opDoorgaandeVaart vlieger
    aangewezenVoorVlieger overdag : Bool) : Bool :=
  art9_01_vanToepassing l &&
    ((zeilplank && opDoorgaandeVaart && l.in_ "16") || (vlieger && !(aangewezenVoorVlieger && overdag)))

/-- Bevinding: het kitesurfverbod van art. 9.05 lid 2 staat in hoofdstuk 9 en geldt dus op elke
rijksvaarweg, niet alleen op de vaarwegen van een bijlage; op gemeentelijke en provinciale
vaarwegen geldt het niet. -/
theorem art9_05_kitesurfenRijkswater :
    art9_05_overtreding ⟨true, []⟩ false false true false true = true ∧
      art9_05_overtreding ⟨false, []⟩ false false true false true = false := ⟨rfl, rfl⟩

/-! ## Art. 9.06: manoeuvreerbaarheid -/

/-- Art. 9.06 lid 1 onder a–e: grote duwstellen en gekoppelde samenstellen (meer dan 193 m lang
of 22,90 m breed) op de vaarwegen van bijlage 17 onder a. -/
@[artikel "9.06" 1]
structure Art9_06_Lid1 where
  /-- a: de maten, formatie en belading staan in het certificaat van onderzoek. -/
  inCertificaat : Bool
  /-- b: niet meer dan zes duwbakken, in afvaart ten hoogste vier met diepgang van 1,50 m of meer
  (zeeschipbakken alleen langszij; vier achter elkaar tellen als één). -/
  duwbakken : Nat
  diepeBakkenInAfvaart : Nat
  /-- c: kopbesturing bedienbaar vanuit de stuurhut. -/
  kopbesturing : Bool
  /-- d: de waterstand te Lobith in cm. -/
  lobith : Nat
  /-- e: geen ADN-certificaatplichtige gevaarlijke stoffen. -/
  adnLading : Bool
  deriving DecidableEq, Repr

@[artikel "9.06" 1]
def art9_06_lid1_toegestaan (f : Art9_06_Lid1) : Bool :=
  f.inCertificaat && decide (f.duwbakken ≤ 6) && decide (f.diepeBakkenInAfvaart ≤ 4) &&
    f.kopbesturing && decide (850 ≤ f.lobith ∧ f.lobith ≤ 1350) && !f.adnLading

/-- Art. 9.06 lid 4–7: de lengte (cm) waarboven een kopbesturing vanuit de stuurhut nodig is,
per onderdeel van bijlage 17. Lid 5 (onder d) geldt alleen voor duwstellen van 137 tot 193 m. -/
@[artikel "9.06"]
def art9_06_kopbesturingVanaf : String → Option Cm
  | "17c" => some 9000
  | "17d" => some 13700
  | "17e" => some 6500
  | "17f" => some 11000
  | _ => none

/-- Art. 9.06 lid 8: de boegschroef van de duwboot telt als kopbesturing als zij op ten hoogste 45%
van de lengte vanaf de kop zit. -/
@[artikel "9.06" 8]
def art9_06_lid8_boegschroefTelt (afstandVanKop lengte : Cm) : Bool :=
  decide (100 * afstandVanKop ≤ 45 * lengte)

/-- **Een duwstel van 193,01 m heeft genoeg aan de boegschroef van de duwboot als die op 45% zit**: lid 8 vervult de eis van kopbesturing uit lid 1 onder c. Bij Lobith tellen 8,50 m
en 13,50 m mee. -/
theorem art9_06_boegschroef :
    let f (kop : Cm) (lobith : Nat) : Art9_06_Lid1 :=
      { inCertificaat := true, duwbakken := 6, diepeBakkenInAfvaart := 4, kopbesturing := art9_06_lid8_boegschroefTelt kop 19301, lobith, adnLading := false }
    art9_06_lid1_toegestaan (f 8685 850) = true ∧ art9_06_lid1_toegestaan (f 8686 850) = false ∧ art9_06_lid1_toegestaan (f 8685 1350) = true ∧
      art9_06_lid1_toegestaan (f 8685 849) = false ∧ art9_06_lid1_toegestaan (f 8685 1351) = false ∧
      art9_06_lid1_toegestaan { f 0 900 with duwbakken := 7 } = false ∧ art9_06_lid1_toegestaan { f 0 900 with diepeBakkenInAfvaart := 5 } = false := by decide

/-! ## Art. 9.07 en 9.08 -/

/-- Art. 9.07 lid 1, 3 en 5: wie zich meldt. Grote schepen van een aangegeven categorie,
bijzondere transporten en drijvende inrichtingen en voorwerpen; kleine schepen met gevaarlijke of
schadelijke stoffen (richtlijn 2002/59/EG art. 3 onder g en h); niet wie zich al op grond van het
Besluit meldingsformaliteiten moet melden. -/
@[artikel "9.07"]
def art9_07_meldplicht (grootAangewezen bijzonderTransport drijvend kleinMetGevaarlijkeStof
    alGemeld : Bool) : Bool :=
  (grootAangewezen || bijzonderTransport || drijvend || kleinMetGevaarlijkeStof) && !alGemeld

/-- Art. 9.07 lid 2 en 4: uitluisteren en zo nodig communiceren op het aangewezen kanaal op de
vaarwegen van bijlage 9 en 10: grote schepen van lid 1, en kleine schepen met de stoffen van lid 3
of met een marifoon. -/
@[artikel "9.07"]
def art9_07_uitluisterplicht (l : Vaarwegligging) (grootAangewezen kleinMetStof
    kleinMetMarifoon : Bool) : Bool :=
  art9_01_vanToepassing l && (l.in_ "9" || l.in_ "10") && (grootAangewezen || kleinMetStof || kleinMetMarifoon)

/-- **Een jacht met een marifoon hoeft zich niet te melden, maar moet wel meeluisteren** (lid 4). Vervoert het gevaarlijke stoffen, dan moet het beide. -/
theorem art9_07_jacht :
    art9_07_meldplicht false false false false false = false ∧ art9_07_uitluisterplicht ⟨true, ["9"]⟩ false false true = true ∧
      art9_07_meldplicht false false false true false = true ∧ art9_07_uitluisterplicht ⟨true, ["9"]⟩ false true false = true := by decide

/-- Art. 9.08: varend brandstof afleveren is op de vaarwegen van bijlage 18 verboden, behalve met
toestemming. -/
@[artikel "9.08"]
def art9_08_overtreding (l : Vaarwegligging) (varendAfleveren toestemming : Bool) : Bool :=
  art9_01_vanToepassing l && l.in_ "18" && varendAfleveren && !toestemming

/-- **Buiten het rijkswater en bijlage 10 legt hoofdstuk 9 niemand iets op**, ook niet op een vaarweg met een naam uit een bijlage (9.01). -/
theorem art9_01_nietVanToepassing (l : Vaarwegligging) (h : art9_01_vanToepassing l = false) (v : Vaartuig) (t : Toestand) (s : MPerUur) (a b c d e : Bool) :
    art9_03_lid1_overtreding l a b c = false ∧ art9_04_lid1_overtreding l v a s b c = false ∧ art9_04_lid2_stuurboordPlicht l a = false ∧
      art9_04_lid6_radarreflectorVereist l a b t = false ∧ art9_05_overtreding l a b c d e = false ∧ art9_07_uitluisterplicht l a b c = false ∧
      art9_08_overtreding l a b = false := by
  simp [art9_03_lid1_overtreding, art9_04_lid1_overtreding, art9_04_lid2_stuurboordPlicht, art9_04_lid6_radarreflectorVereist, art9_05_overtreding,
    art9_07_uitluisterplicht, art9_08_overtreding, h]

end Wetgeving.Binnenvaartpolitiereglement
