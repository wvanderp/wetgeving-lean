import Basis.Verwijzing

/-!
# Wet basisadministraties persoonsgegevens BES, art. 10 lid 1: wat er op de persoonslijst staat

Bron: BWBR0028208, toestand 1 oktober 2026. <https://wetten.overheid.nl/BWBR0028208/2026-10-01>

Alleen uitgewerkt voor zover de Wet basisregistratie personen gegevens van deze persoonslijst overneemt (art. 2.84 en 2.85 van die wet).
-/

namespace Wetgeving.WetBasisadministratiesPersoonsgegevensBES

/-- Art. 10 lid 1 onder a: de algemene gegevens. Onderdeel 1° en 7° zijn gesplitst, omdat andere regels maar een deel ervan gebruiken. -/
@[artikel "10" 1]
inductive AlgemeenGegevenBES where
  /-- 1°: burgerlijke staat. -/
  | naam | geboorte | geslacht | overlijden
  /-- 1°: ouders, huwelijk, partnerschap en kinderen. -/
  | overigeBurgerlijkeStaat
  /-- 2°. -/
  | overledenKind
  | curatele
  | gezag
  | nationaliteit
  | verblijfstitel
  /-- 7°: adres, verblijf in en vertrek uit het openbaar lichaam. -/
  | adres | verblijf | vertrek
  /-- 8°: van de ingeschrevene en zijn naasten. -/
  | administratienummers
  /-- 9°: van de ingeschrevene. -/
  | burgerservicenummer
  /-- 9°: van zijn naasten. -/
  | burgerservicenummersNaasten
  | naamgebruik
  deriving DecidableEq, Repr

/-- Het nummer van het onderdeel van art. 10 lid 1 onder a. -/
@[artikel "10" 1]
def AlgemeenGegevenBES.onderdeel : AlgemeenGegevenBES → Nat
  | .naam | .geboorte | .geslacht | .overlijden | .overigeBurgerlijkeStaat => 1
  | .overledenKind => 2
  | .curatele => 3
  | .gezag => 4
  | .nationaliteit => 5
  | .verblijfstitel => 6
  | .adres | .verblijf | .vertrek => 7
  | .administratienummers => 8
  | .burgerservicenummer | .burgerservicenummersNaasten => 9
  | .naamgebruik => 10

/-- Art. 10 lid 1 onder c: de administratieve gegevens. -/
@[artikel "10" 1]
inductive AdministratiefGegevenBES where
  | inschrijving
  | aktenEnRechtsgrond
  /-- 3°: onjuistheid, strijd met de openbare orde, onderzoek en andere bijhoudingsgegevens. -/
  | onjuistheidEnOnderzoek
  | systematischeVerstrekking
  /-- 5°: niet-verstrekking volgens art. 28. -/
  | nietVerstrekking
  deriving DecidableEq, Repr

/-- Het nummer van het onderdeel van art. 10 lid 1 onder c. -/
@[artikel "10" 1]
def AdministratiefGegevenBES.onderdeel : AdministratiefGegevenBES → Nat
  | .inschrijving => 1
  | .aktenEnRechtsgrond => 2
  | .onjuistheidEnOnderzoek => 3
  | .systematischeVerstrekking => 4
  | .nietVerstrekking => 5

end Wetgeving.WetBasisadministratiesPersoonsgegevensBES
