import Basis.Verwijzing
/-! Wom paragraaf V, strafbepaling. -/

namespace Wetgeving.WetOpenbareManifestaties

/-- Wom art. 11 lid 1 onder a: houden van of deelnemen aan een manifestatie waarvoor
de vereiste kennisgeving ontbreekt of waarvoor een verbod is gegeven. -/
@[artikel "11" 1]
def art11_lid1a_overtreding (houdtOfNeemtDeel vereisteKennisgevingOntbreekt verbodGegeven : Bool) :
    Bool :=
  houdtOfNeemtDeel && (vereisteKennisgevingOntbreekt || verbodGegeven)

/-- De voorschriften, beperkingen, aanwijzingen en opdrachten opgesomd in Wom art. 11 lid 1 b. -/
@[artikel "11"]
inductive Art11_Maatregel where
  | voorschriftOfBeperkingArt5
  | aanwijzingArt6
  | aanwijzingArt9Lid2
  | opdrachtArt7
  | opdrachtArt8Lid1
  | opdrachtArt9Lid3
  deriving DecidableEq, Repr

/-- Wom art. 11 lid 1 onder b: handelen in strijd met een van de opgesomde maatregelen.
De toepasselijke maatregel en overtreding daarvan worden in het concrete geval vastgesteld. -/
@[artikel "11" 1]
def art11_lid1b_overtreding (geschondenMaatregel : Option Art11_Maatregel) : Bool :=
  geschondenMaatregel.isSome

/-- Wom art. 11 lid 1: maximale hechtenis in maanden voor de overtredingen van lid 2. -/
@[artikel "11"]
def art11_maxHechtenisMaanden : Nat := 2

/-- Wom art. 11 lid 1: categorie van de alternatieve geldboete. -/
@[artikel "11"]
def art11_boetecategorie : Nat := 2

end Wetgeving.WetOpenbareManifestaties
