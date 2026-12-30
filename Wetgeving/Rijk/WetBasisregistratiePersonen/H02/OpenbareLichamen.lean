import Wetgeving.Rijk.WetBasisregistratiePersonen.H02.NietIngezetenen
import Wetgeving.Rijk.WetBasisadministratiesPersoonsgegevensBES.H02.Persoonslijst

/-!
# Wet BRP, hoofdstuk 2, afdeling 3: ingezetenen van een openbaar lichaam (art. 2.82–2.86)

Bron: BWBR0033715, toestand 1 oktober 2026 (zie `H01/Algemeen.lean`). De afdeling geldt sinds 11 november 2025 (Stb. 2025, 304).

De inwoners van Bonaire, Sint Eustatius en Saba staan in de basisadministratie van hun eiland. De basisregistratie personen neemt daaruit een klein
deel over, vooral om het burgerservicenummer te kunnen gebruiken. Onze Minister doet dat vanzelf; de burger hoeft niets aan te geven.
-/

namespace Wetgeving.WetBasisregistratiePersonen

open WetBasisadministratiesPersoonsgegevensBES (AlgemeenGegevenBES AdministratiefGegevenBES)

/-! ## § 1. Art. 2.82: toepassingsbereik -/

/-- Art. 2.82 lid 1: afdeling 3 geldt voor wie als ingezetene van een openbaar lichaam is of wordt ingeschreven, en voor wie dat bij overlijden was. -/
@[artikel "2.82" 1]
def art2_82_vanToepassing (olIngeschreven olBijOverlijden : Bool) : Bool := olIngeschreven || olBijOverlijden

/-- **De drie afdelingen dekken samen iedere ingeschrevene.** Afdeling 2 is de rest: zij geldt precies als afdeling 1 en 3 niet gelden. -/
theorem art2_1_63_82_dekkend (a b c d : Bool) :
    art2_63_vanToepassing a b c d = !(art2_1_lid1_vanToepassing a b || art2_82_vanToepassing c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Art. 2.82 lid 2 en 3: na het vertrek van het eiland komen er geen nieuwe algemene gegevens bij, behalve over feiten uit de tijd dat iemand er
woonde of in gevallen die de AMvB noemt. -/
@[artikel "2.82" 2, artikel "2.82" 3]
def art2_82_nieuwGegevenOpnemen (nogIngezeteneOL feitUitDieTijd amvb : Bool) : Bool := nogIngezeteneOL || feitUitDieTijd || amvb

/-- Voor inwoners van de eilanden geldt hier dezelfde regel als voor ingezetenen (art. 2.1). -/
theorem art2_82_alsArt2_1 (a b c : Bool) : art2_82_nieuwGegevenOpnemen a b c = art2_1_nieuwGegevenOpnemen a b c := rfl

/-- Art. 2.63 lid 3 en 2.82 lid 4 en 5: bij welke overgang de gegevens opnieuw worden vastgesteld, en volgens de regels van welke groep. Wie
niet-ingezetene wordt, houdt zijn gegevens. -/
@[artikel "2.63" 3, artikel "2.82" 4, artikel "2.82" 5]
def opnieuwVolgens (van naar : Inschrijvingsvorm) : Option Inschrijvingsvorm :=
  if van = naar || naar = .nietIngezetene then none else some naar

/-- **Van Rotterdam naar Bonaire en terug: beide keren begint de registratie opnieuw.** Bij vertrek naar een ander land niet. -/
theorem opnieuwVolgens_heenEnTerug :
    opnieuwVolgens .ingezetene .openbaarLichaam = some .openbaarLichaam ∧ opnieuwVolgens .openbaarLichaam .ingezetene = some .ingezetene ∧
      opnieuwVolgens .ingezetene .nietIngezetene = none ∧ opnieuwVolgens .openbaarLichaam .nietIngezetene = none := by decide

/-! ## § 2. Art. 2.83: de inschrijving -/

/-- Art. 2.83: Onze Minister schrijft ambtshalve in, tenzij iemand al is ingeschreven. -/
@[artikel "2.83" 1, artikel "2.83" 2]
def art2_83_inschrijven (alIngeschreven : Bool) : Bool := !alIngeschreven

/-- **Wie al als niet-ingezetene bekend was, wordt niet nog eens ingeschreven, maar krijgt wel nieuwe gegevens.** Eén persoon houdt één persoonslijst. -/
theorem art2_83_eenPersoonslijst :
    art2_83_inschrijven true = false ∧ opnieuwVolgens .nietIngezetene .openbaarLichaam = some .openbaarLichaam := by decide

/-! ## § 3. Art. 2.84 en 2.85: de gegevens en hun bron -/

/-- Art. 2.84 lid 1 onder a: de algemene gegevens over een ingezetene van een openbaar lichaam. -/
@[artikel "2.84" 1]
inductive Art2_84_AlgemeenGegeven where
  /-- 1°: naam, geboorte, geslacht en overlijden. -/
  | burgerlijkeStaat
  | nationaliteit
  | burgerservicenummer
  /-- 4°: het adres in de zin van art. 1 lid 1 onder n en lid 2 van de Wet basisadministraties persoonsgegevens BES. -/
  | adres
  deriving DecidableEq, Repr

/-- Art. 2.84 lid 1 onder b: de administratieve gegevens. -/
@[artikel "2.84" 1]
inductive Art2_84_AdministratiefGegeven where
  | inschrijving
  /-- 2°: onjuistheid, strijd met de openbare orde, onderzoek en andere bijhoudingsgegevens. -/
  | onjuistheidEnOnderzoek
  | verstrekkingsbeperking
  deriving DecidableEq, Repr

/-- Hetzelfde gegeven bij een ingezetene (art. 2.7). -/
def Art2_84_AlgemeenGegeven.alsArt2_7 : Art2_84_AlgemeenGegeven → Art2_7_AlgemeenGegeven
  | .burgerlijkeStaat => .burgerlijkeStaat
  | .nationaliteit => .nationaliteit
  | .burgerservicenummer => .burgerservicenummer
  | .adres => .adresEnVerblijf

/-- **Of een inwoner van Bonaire daar mag verblijven, staat niet in de basisregistratie**, en ook niets over gezag, curatele of naasten. Voor
niet-ingezetenen wordt het verblijfsrecht wel opgenomen. -/
theorem art2_84_zonderVerblijfsrecht :
    (∀ g : Art2_84_AlgemeenGegeven, g.alsArt2_7 ≠ .verblijfsrecht ∧ g.alsArt2_7 ≠ .gezag ∧ g.alsArt2_7 ≠ .curatele ∧ g.alsArt2_7 ≠ .bsnVerwanten) ∧
      Art2_69_AlgemeenGegeven.verblijfsrecht.alsArt2_7 = some .verblijfsrecht :=
  ⟨by intro g; cases g <;> decide, rfl⟩

/-- Art. 2.84 lid 2 met art. 2.7 lid 3: elk van deze algemene gegevens blijft staan, behalve bij verwijdering volgens art. 2.57. -/
@[artikel "2.84" 2]
def art2_84_lid2_blijftOpgenomen (g : Art2_84_AlgemeenGegeven) (verwijderdArt2_57 : Bool) : Bool :=
  art2_7_lid3_blijftOpgenomen g.alsArt2_7 verwijderdArt2_57

/-- Gegevens die wél zomaar mogen verdwijnen, kent afdeling 3 niet. -/
theorem art2_84_lid2_allesBlijft (g : Art2_84_AlgemeenGegeven) (b : Bool) : art2_84_lid2_blijftOpgenomen g b = !b := by cases g <;> rfl

/-- Art. 2.84 lid 1 onder a en 2.85 lid 1: welke algemene gegevens van de persoonslijst op het eiland worden overgenomen. -/
@[artikel "2.84" 1, artikel "2.85" 1]
def art2_85_lid1_overgenomen : AlgemeenGegevenBES → Option Art2_84_AlgemeenGegeven
  | .naam | .geboorte | .geslacht | .overlijden => some .burgerlijkeStaat
  | .nationaliteit => some .nationaliteit
  | .burgerservicenummer => some .burgerservicenummer
  | .adres => some .adres
  | _ => none

/-- Art. 2.85 lid 2: bij wijziging van deze onderdelen van art. 10 lid 1 onder a werkt Onze Minister de basisregistratie onverwijld bij. -/
@[artikel "2.85" 2]
def art2_85_lid2_onderdelen : List Nat := [1, 5, 7, 8, 9]

/-- **Elk overgenomen gegeven wordt ook bijgehouden.** De lijst van lid 2 mist er geen. -/
theorem art2_85_lid2_volledig (g : AlgemeenGegevenBES) (h : (art2_85_lid1_overgenomen g).isSome = true) :
    art2_85_lid2_onderdelen.contains g.onderdeel = true := by
  revert h; cases g <;> decide

/-- Art. 2.85 lid 1 en 2: de administratieve gegevens die van het eiland komen; de gegevens over de inschrijving zelf maakt Onze Minister. -/
@[artikel "2.85" 1, artikel "2.85" 2]
def art2_85_administratief : AdministratiefGegevenBES → Option Art2_84_AdministratiefGegeven
  | .onjuistheidEnOnderzoek => some .onjuistheidEnOnderzoek
  | .nietVerstrekking => some .verstrekkingsbeperking
  | _ => none

/-- Lid 2 noemt van de administratieve gegevens onderdeel 3° en 5°. Dat zijn precies de twee die worden overgenomen. -/
theorem art2_85_administratief_onderdelen (g : AdministratiefGegevenBES) :
    (art2_85_administratief g).isSome = [3, 5].contains g.onderdeel := by cases g <;> decide

/-- De status op de persoonslijst van iemand die van het eiland is vertrokken terwijl zijn laatste adres er nog staat, als alleen wordt opgenomen
wat art. 2.84 toelaat. -/
def persoonslijstNaVertrek : Persoonslijststatus where
  adresInNederlandseGemeente := false
  adresInOpenbaarLichaam := true
  vertrekOpenbaarLichaamActueel := (art2_85_lid1_overgenomen .vertrek).isSome

/-- **Bevinding: het vertrek van een eiland kan naar de letter niet worden opgenomen.** Volgens art. 1.1 onder ab eindigt het ingezetenschap als het
vertrek op de persoonslijst staat. Maar art. 2.84 noemt "uitsluitend" vier algemene gegevens, en daarvan gaat 4° alleen over het adres; art. 2.7
noemt voor ingezetenen ook verblijf en vertrek. Wie van Bonaire naar een ander land verhuist, blijft dan ingezetene van een openbaar lichaam. -/
theorem art2_84_vertrekOntbreekt :
    art2_85_lid1_overgenomen .vertrek = none ∧ art1_1_ab_ingezeteneOpenbaarLichaam persoonslijstNaVertrek = true ∧
      persoonslijstNaVertrek.vorm = .openbaarLichaam := by decide

/-! ## § 4. Art. 2.86: de rechten van de burger -/

/-- Waar een inwoner van een eiland zijn verzoek doet. -/
@[artikel "2.86"]
inductive LoketOL where
  | inschrijfvoorziening
  | bestuurscollege
  deriving DecidableEq, Repr

/-- Art. 2.86: welke verzoeken aan Onze Minister mogelijk zijn. Van art. 2.56a geldt alleen lid 4 (verwijdering). Geheimhouding (art. 2.59) staat er niet
bij: daarvoor gaat het verzoek naar het bestuurscollege (art. 28 Wet basisadministraties persoonsgegevens BES). -/
@[artikel "2.86"]
def art2_86_verzoekMogelijk : Art2_53_Verzoek → Bool
  | .inzage | .overledenKind | .verwijdering | .rectificatie => true
  | .naamgebruik | .geheimhouding => false

vereist WetBasisadministratiesPersoonsgegevensBES art "28" lid 1 voor art2_86_verzoekMogelijk omdat "geheimhouding vraagt men op het eiland"

/-- Een niet-ingezetene vraagt geheimhouding wel aan Onze Minister (art. 2.81 lid 2). Verder zijn de verzoeken dezelfde. -/
theorem art2_86_art2_81 (v : Art2_53_Verzoek) :
    (art2_86_verzoekMogelijk v = art2_81_verzoekMogelijk v) ↔ v ≠ .geheimhouding := by cases v <;> decide

/-- Art. 2.86 met art. 2.60 onder g: welke beslissing van Onze Minister met een besluit in de zin van de Awb gelijkstaat. -/
@[artikel "2.86"]
def art2_86_gelijkgesteld (b : Art2_60_Beslissing) : Option Art2_60_Beslissing := if b = .verzoekGeweigerd then some b else none

/-- **Tegen een geweigerd verzoek staat bezwaar en beroep open.** Over een aantekening of een ambtshalve wijziging zegt afdeling 3 niets; dan beslist art. 1:3
Awb zelf. Het eiland neemt die beslissingen, en daartegen staat daar rechtsbescherming open. -/
theorem art2_86_besluit (f : Awb.Besluitfeiten) :
    art2_60_besluitAwb (art2_86_gelijkgesteld .verzoekGeweigerd) f ∧
      (art2_60_besluitAwb (art2_86_gelijkgesteld .aantekening) f ↔ Awb.art1_3_besluit f) :=
  ⟨.inl rfl, by simp [art2_60_besluitAwb, art2_86_gelijkgesteld]⟩

end Wetgeving.WetBasisregistratiePersonen
