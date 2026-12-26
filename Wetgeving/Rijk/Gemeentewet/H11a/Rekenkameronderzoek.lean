import Wetgeving.Rijk.Gemeentewet.H04a.Rekenkamer
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Vormen

/-!
# Gemeentewet, hoofdstuk XIa: de bevoegdheid van de rekenkamer (art. 182–185a)

Bron: BWBR0005416, toestand 1 oktober 2026.
<https://wetten.overheid.nl/BWBR0005416/2026-10-01>
-/

namespace Wetgeving.Gemeentewet

/-- Wat de rekenkamer onderzoekt (art. 182 lid 1). -/
@[artikel "182" 1]
inductive Onderzoeksvraag where
  | doelmatigheid | doeltreffendheid | rechtmatigheid
  /-- De controle van de jaarrekening is voor de accountant (art. 213 lid 2). -/
  | controleJaarrekening
  deriving DecidableEq, Repr

@[inherit_doc Onderzoeksvraag, artikel "182" 1]
def Onderzoeksvraag.voorRekenkamer (v : Onderzoeksvraag) : Bool := v != .controleJaarrekening

/-- Art. 182 lid 2 en 3: de rekenkamer kiest zelf. Een verzoek van de raad verplicht haar niet, en werk van anderen kan zij gebruiken
zonder haar eigen onderzoek op te geven. -/
@[artikel "182" 2, artikel "182" 3]
def art182_stelIn (rekenkamerWil _verzoekRaad _controleDoorAnderen : Bool) : Bool := rekenkamerWil

/-- Art. 183 lid 1 en 3: welke documenten de rekenkamer mag onderzoeken: die bij het gemeentebestuur berusten, en de administratie die
aan een derde is uitbesteed. -/
@[artikel "183" 1, artikel "183" 3]
def art183_magOnderzoeken (bijGemeentebestuur uitbesteedeAdministratie nodigVolgensRekenkamer : Bool) : Bool :=
  (bijGemeentebestuur || uitbesteedeAdministratie) && nodigVolgensRekenkamer

/-- Art. 183 lid 2: het gemeentebestuur geeft alle inlichtingen die de rekenkamer nodig vindt. Een beroep op het openbaar belang, zoals
tegenover raadsleden (art. 169 lid 3), staat er niet bij. -/
@[artikel "183" 2]
def art183_lid2_moetInlichten (nodigVolgensRekenkamer _strijdMetOpenbaarBelang : Bool) : Bool := nodigVolgensRekenkamer

/-! ## Art. 184: instellingen buiten de gemeente -/

/-- Het aandelenbezit in een nv of bv, in aandelen (art. 184 lid 1 onder b en c). -/
@[artikel "184" 1]
structure Aandelen where
  geplaatst : Nat
  gemeente : Nat
  /-- Andere gemeenten, provincies, waterschappen en de Staat. -/
  andereOverheden : Nat
  deriving DecidableEq, Repr

/-- Een instelling waar de rekenkamer onderzoek kan doen (art. 184 lid 1). -/
@[artikel "184" 1]
inductive Instelling where
  /-- a: het samenwerkingsverband van een gemeenschappelijke regeling waaraan de gemeente deelneemt. -/
  | gemeenschappelijkeRegeling (vorm : WetGemeenschappelijkeRegelingen.Vorm) (neemtDeel : Bool)
  /-- b en c: nv of bv. -/
  | vennootschap (a : Aandelen)
  /-- b en c, slot: een nv of bv waarvan zo'n vennootschap, al dan niet via andere, meer dan de helft houdt. -/
  | dochter (moeder : Aandelen) (meerderheid : Bool)
  /-- d: ontvangt een subsidie, lening of garantie ten laste van de begroting. -/
  | gesubsidieerd
  /-- e: levert voor een publieke taak ten laste van de begroting; `controlerecht`: de gemeente bedong controle. -/
  | leverancier (controlerecht : Bool)
  deriving DecidableEq, Repr

/-- Onder welk onderdeel van art. 184 lid 1 de vennootschap valt: b als de gemeente alleen meer dan de helft heeft, c als dat samen met
andere overheden zo is. -/
@[artikel "184" 1]
def Aandelen.onderdeel (a : Aandelen) : Option Char :=
  if a.gemeente == 0 then none
  else if a.geplaatst < 2 * a.gemeente then some 'b'
  else if decide (1 ≤ a.andereOverheden) && decide (a.geplaatst < 2 * (a.gemeente + a.andereOverheden)) then some 'c'
  else none

/-- Precies de helft is niet genoeg. Vier gemeenten met elk een kwart zitten samen wel boven de helft. -/
example : ({ geplaatst := 100, gemeente := 50, andereOverheden := 0 } : Aandelen).onderdeel = none ∧
    ({ geplaatst := 100, gemeente := 51, andereOverheden := 0 } : Aandelen).onderdeel = some 'b' ∧
    ({ geplaatst := 100, gemeente := 25, andereOverheden := 75 } : Aandelen).onderdeel = some 'c' := by decide

/-- Art. 184 lid 1 en 6: valt de instelling onder de rekenkamer, voor dit jaar? `jaarRelevant`: het jaar van de deelneming, het
aandelenbezit, de subsidie of de betaling. Financiële ondernemingen vallen erbuiten. -/
@[artikel "184" 1, artikel "184" 6]
def Instelling.onderzoekbaar (i : Instelling) (jaarRelevant financieleOnderneming : Bool) : Bool :=
  jaarRelevant && !financieleOnderneming && match i with
    | .gemeenschappelijkeRegeling v d => v.eigenBestuur && d
    | .vennootschap a => a.onderdeel.isSome
    | .dochter m meer => m.onderdeel.isSome && meer
    | .gesubsidieerd => true
    | .leverancier c => c

vereist WetOpHetFinancieelToezicht art "1:1" voor Instelling.onderzoekbaar omdat "financiële onderneming en elektronischgeldinstelling"

/-- **Voert een centrumgemeente de taken uit, dan kan de rekenkamer van een andere gemeente daar niet onderzoeken.** Lid 1 onder a noemt alleen het
openbaar lichaam, de bedrijfsvoeringsorganisatie en het gemeenschappelijk orgaan. -/
theorem Instelling.centrumgemeente (d : Bool) : (Instelling.gemeenschappelijkeRegeling .centrum d).onderzoekbaar true false = false ∧
    (Instelling.gemeenschappelijkeRegeling .openbaarLichaam d).onderzoekbaar true false = d ∧
    (Instelling.gemeenschappelijkeRegeling .bedrijfsvoeringsorganisatie d).onderzoekbaar true false = d ∧
    (Instelling.gemeenschappelijkeRegeling .gemeenschappelijkOrgaan d).onderzoekbaar true false = d := by cases d <;> decide

/-- De stappen van een onderzoek bij een instelling (art. 184 lid 3–5). -/
@[artikel "184" 3, artikel "184" 4, artikel "184" 5]
inductive Instellingsstap where
  /-- Lid 3: documenten bij de gemeente inzien en inlichtingen vragen. -/
  | inlichtingen
  /-- Lid 3: ontbrekende documenten vorderen. -/
  | documentenVorderen (ontbreken : Bool)
  /-- Lid 4: onderzoek bij de instelling zelf; de raad en het college zijn ingelicht, en zo nodig de anderen. -/
  | onderzoekTerPlaatse (documentenGevenAanleiding raadEnCollegeIngelicht anderenIngelicht : Bool)
  /-- Lid 4: onderzoek naar het gevoerde beleid. -/
  | beleidsonderzoek (documentenGevenAanleiding raadEnCollegeIngelicht anderenIngelicht : Bool)
  deriving DecidableEq, Repr

/-- Art. 184 lid 2–5: mag de stap? Beleid onderzoeken kan alleen bij gemeenschappelijke regelingen. Bij die regelingen zijn "anderen" de
rekenkamers van de deelnemende gemeenten, provincies en waterschappen, bij een vennootschap van meer overheden (onder c) de besturen daarvan. -/
@[artikel "184" 2, artikel "184" 3, artikel "184" 4, artikel "184" 5]
def Instellingsstap.toegestaan (i : Instelling) : Instellingsstap → Bool
  | .inlichtingen => true
  | .documentenVorderen o => o
  | .onderzoekTerPlaatse aanleiding ingelicht anderen =>
      aanleiding && ingelicht && match i with
        | .vennootschap a | .dochter a _ => a.onderdeel != some 'c' || anderen
        | _ => true
  | .beleidsonderzoek aanleiding ingelicht anderen =>
      aanleiding && ingelicht && match i with
        | .gemeenschappelijkeRegeling _ _ => anderen
        | _ => false

/-- Art. 184a: de rekenkamer houdt toezicht op art. 213 lid 8 (de scheiding van controle en advies bij accountants). -/
@[artikel "184a"]
def art184a_toezichtOp : String × Nat := ("213", 8)

/-! ## Art. 185 en 185a: rapport en verslag -/

/-- Een rapport van de rekenkamer (art. 185). -/
@[artikel "185"]
structure Rekenkamerrapport where
  /-- Lid 1: het rapport bevat gegevens die naar hun aard vertrouwelijk zijn. -/
  bevatVertrouwelijk : Bool
  /-- Lid 2: het onderzochte orgaan kon binnen redelijke termijn reageren. -/
  wederhoor : Bool
  /-- Lid 5: afschrift aan raad en college, en zo nodig aan de instelling en de andere aandeelhouders: gemeenten, provincies, waterschappen
  of het Rijk. -/
  verzonden : Bool
  /-- Lid 6. -/
  openbaar : Bool
  deriving DecidableEq, Repr

/-- Art. 185 lid 1, 2, 5 en 6: het rapport is in orde. Omdat het openbaar is, moet het vertrouwelijke eruit; dat kan de raad apart
krijgen (lid 3). -/
@[artikel "185" 1, artikel "185" 2, artikel "185" 5, artikel "185" 6]
def Rekenkamerrapport.inOrde (r : Rekenkamerrapport) : Bool := !r.bevatVertrouwelijk && r.wederhoor && r.verzonden && r.openbaar

/-- Wie bericht krijgt over de bevindingen (art. 185 lid 3). -/
@[artikel "185" 3]
inductive Rapportontvanger where
  | raad | college | instelling
  deriving DecidableEq, Repr

/-- Art. 185 lid 3: vertrouwelijke gegevens kan alleen de raad krijgen, en voorstellen alleen raad en college. -/
@[artikel "185" 3]
def Rapportontvanger.kanKrijgen (vertrouwelijk voorstel : Bool) (o : Rapportontvanger) : Bool :=
  (!vertrouwelijk || o == .raad) && (!voorstel || o != .instelling)

/-- Art. 185 lid 4: het jaarverslag is klaar "voor 1 april". -/
@[artikel "185" 4]
def art185_lid4_tijdig (verslagjaar : Nat) (opgesteld : Datum) : Bool := decide (opgesteld.nr < Datum.nr ⟨verslagjaar + 1, 4, 1⟩)

/-- Art. 185a: het jaarlijkse overzicht van het college: elk voorstel van de rekenkamer, met standpunt en vervolg. -/
@[artikel "185a"]
def art185a_volledig (voorstellen : List (Bool × Bool)) : Bool := voorstellen.all fun (standpunt, vervolg) => standpunt && vervolg

end Wetgeving.Gemeentewet
