import Basis.Verwijzing
import Wetgeving.Rijk.WetOpenbareManifestaties.H02.Bevoegdheden
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Straffen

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

/-- Wom art. 11 lid 1: een van beide onderdelen. -/
@[artikel "11" 1]
def art11_lid1_overtreding (houdtOfNeemtDeel vereisteKennisgevingOntbreekt verbodGegeven : Bool)
    (geschondenMaatregel : Option Art11_Maatregel) : Bool :=
  art11_lid1a_overtreding houdtOfNeemtDeel vereisteKennisgevingOntbreekt verbodGegeven ||
    art11_lid1b_overtreding geschondenMaatregel

/-- Wom art. 11 lid 1: hechtenis van ten hoogste twee maanden of geldboete van de tweede categorie. De feiten zijn
overtredingen (lid 2). -/
@[artikel "11"]
def art11_straf : WetboekVanStrafrecht.Strafbedreiging where
  hechtenis := some (.maanden 2)
  geldboete := .categorie .tweede

/-- Wom art. 11 lid 1 met art. 5 en 7: een te late kennisgeving is zelf niet strafbaar. Zij is wel grond voor een verbod, en wie
daarna toch meedoet, is strafbaar. -/
theorem art11_teLaat_pasStrafbaarNaVerbod :
    art11_lid1_overtreding true false false none = false ∧
      art5_grondVoorVerbod true true true false false {} = true ∧
      art11_lid1_overtreding true false true none = true := by decide

/-- Wom art. 11 lid 1 met art. 7 onder a: waar een deelnemer onder a strafbaar is, kan de burgemeester de manifestatie ook laten
beëindigen, zonder dat een belang van art. 2 nodig is. -/
theorem art11_lid1a_dusBeëindigen (deel ontbreekt verbod strijd : Bool) (b : Art2_Belangen)
    (h : art11_lid1a_overtreding deel ontbreekt verbod = true) :
    art7_grondVoorBeëindiging true ontbreekt verbod strijd b = true := by
  cases ontbreekt <;> cases verbod <;> simp_all [art11_lid1a_overtreding, art7_grondVoorBeëindiging]

end Wetgeving.WetOpenbareManifestaties
